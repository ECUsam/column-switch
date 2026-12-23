// Based on the public Plonky3 WHIR benchmark parameters and prescribed-point trait.
// All Merkle trees, field arithmetic, commitments and proof logic are upstream.
use p3_challenger::{CanObserve, FieldChallenger, HashChallenger, SerializingChallenger32};
use p3_commit::MultilinearPcs;
use p3_dft::Radix2DFTSmallBatch;
use p3_field::extension::BinomialExtensionField;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::dense::RowMajorMatrix;
use p3_merkle_tree::MerkleTreeMmcs;
use p3_multilinear_util::{point::Point, poly::Poly};
use p3_sha256::{Sha256, Sha256Compress};
use p3_sumcheck::layout::{Layout, SuffixProver, Table, observe_commitment};
use p3_sumcheck::{OpeningBatch, OpeningProtocol, PrescribedPointPcs, TableShape, TableSpec};
use p3_symmetric::SerializingHasher;
use p3_whir::{FoldingFactor, ProtocolParameters, SecurityAssumption, WhirConfig, WhirProver};

use std::{hint::black_box, time::Instant};

const LOG_N: usize = 20;
const N: usize = 1 << LOG_N;
const REPS: u128 = 21;
type E = BinomialExtensionField<F, 8>;
type Ch = SerializingChallenger32<F, HashChallenger<u8, Sha256, 32>>;
type M = MerkleTreeMmcs<F, u8, SerializingHasher<Sha256>, Sha256Compress, 2, 32>;
type D = Radix2DFTSmallBatch<F>;
type L = SuffixProver<F, E>;
type Pcs = WhirProver<E, F, D, M, Ch, L>;

fn bind(ch: &mut Ch, pt: &Point<E>, value: E) {
    ch.observe(F::from_u32(0x31_4d4c45));
    ch.observe_algebra_slice(pt.as_slice());
    ch.observe_algebra_element(value);
}

pub(super) fn run(profile: &str, seed: u64, random: bool) {
    let (regime, start, pow_bits) = match profile {
        "capacity" => (SecurityAssumption::CapacityBound, 1, 20),
        "johnson" => (SecurityAssumption::JohnsonBound, 1, 20),
        "johnson8" => (SecurityAssumption::JohnsonBound, 3, 18),
        "low2" => (SecurityAssumption::JohnsonBound, 1, 11),
        "low4" => (SecurityAssumption::JohnsonBound, 2, 11),
        "johnson16" => (SecurityAssumption::JohnsonBound, 4, 18),
        "low8" => (SecurityAssumption::JohnsonBound, 3, 11),
        "caplow" => (SecurityAssumption::CapacityBound, 1, 11),
        _ => panic!("unknown profile"),
    };
    let target = std::env::var("DUEL_TARGET")
        .unwrap_or_else(|_| "130".to_owned())
        .parse()
        .unwrap();
    let fold = std::env::var("DUEL_FOLD").unwrap_or_else(|_| "4".to_owned());
    let (folding_factor, initial_fold) = match fold.as_str() {
        "4" | "44" => (FoldingFactor::Constant(4), 4),
        "53" => (FoldingFactor::ConstantFromSecondRound(5, 3), 5),
        _ => panic!("Expected DUEL_FOLD=4 or 53"),
    };
    println!("hash=SHA256 folding={fold} point=base");
    let init = Instant::now();
    let mmcs = M::new(SerializingHasher::new(Sha256), Sha256Compress, 0);
    let params = ProtocolParameters {
        security_level: target,
        pow_bits,
        round_log_inv_rates: vec![],
        folding_factor,
        soundness_type: regime,
        starting_log_inv_rate: start,
    };
    let cfg = WhirConfig::<E, F, Ch>::new_with_initial_claims(LOG_N, params, 1)
        .expect("profile rejected");
    assert!(cfg.check_pow_bits());
    let mut queries: Vec<_> = cfg
        .round_parameters()
        .iter()
        .map(|r| r.num_queries)
        .collect();
    queries.push(cfg.terminal().num_queries);
    let max_pow = cfg.max_pow_bits();
    let dft = D::new(1 << cfg.max_fft_size());
    let pcs = Pcs::new(cfg, dft, mmcs);
    let protocol = OpeningProtocol::new(vec![TableSpec::new(
        TableShape::new(LOG_N, 1),
        vec![OpeningBatch::new(vec![0], vec![])],
    )]);
    let empty = Ch::from_hasher(Vec::new(), Sha256);
    let setup_ns = init.elapsed().as_nanos();
    let evidence = pcs
        .prescribed_security(&protocol)
        .expect("upstream report unavailable");
    let algebraic_bits = evidence.error().bits();
    assert!(algebraic_bits.is_finite() && algebraic_bits >= 128.);
    println!(
        "per_term={target} upstream_algebraic_bits={algebraic_bits:.6} budget={pow_bits} max_pow={max_pow} log_inverse_rate={start} queries={queries:?}"
    );
    let mut stream = super::Rng(seed);
    let mut draw = || F::from_u32(stream.sample(F::ORDER_U32));
    let raw: Vec<F> = (0..N)
        .map(|i| if random { draw() } else { F::from_usize(i) })
        .collect();
    println!(
        "edge={},{},{}",
        raw[0].as_canonical_u32(),
        raw[N / 2].as_canonical_u32(),
        raw[N - 1].as_canonical_u32()
    );
    let point = Point::new(
        (0..LOG_N)
            .map(|_| {
                if random {
                    E::from(draw())
                } else {
                    E::from_u32(7)
                }
            })
            .collect(),
    );
    // Digest exactly the same canonical u32le stream as the other drivers.
    {
        use p3_symmetric::CryptographicHasher;
        let mut fixture = Vec::with_capacity((N + LOG_N) * 4);
        for x in &raw {
            fixture.extend_from_slice(&x.as_canonical_u32().to_le_bytes());
        }
        for &x in point.as_slice() {
            let y: F = <E as p3_field::BasedVectorSpace<F>>::as_basis_coefficients_slice(&x)[0];
            assert_eq!(x, E::from(y));
            fixture.extend_from_slice(&y.as_canonical_u32().to_le_bytes());
        }
        let digest: [u8; 32] = Sha256.hash_slice(&fixture);
        print!("fixture_sha256=");
        for byte in digest {
            print!("{byte:02x}");
        }
        println!();
    }
    let input = Poly::<F>::new(raw.clone());
    let t = Instant::now();
    let expected = input.eval_base(&point);
    let eval_ns = t.elapsed().as_nanos();
    let y: F = <E as p3_field::BasedVectorSpace<F>>::as_basis_coefficients_slice(&expected)[0];
    assert_eq!(expected, E::from(y));
    println!("public_value={}", y.as_canonical_u32());
    if !random {
        assert_eq!(expected, E::from_usize(7 * (N - 1)));
    }
    drop(input);
    let points = [point];
    let mut ch = empty.clone();
    let t = Instant::now();
    let witness = L::new_witness(vec![Table::new(RowMajorMatrix::new(raw, N))], initial_fold);
    let (commitment, data) =
        <Pcs as MultilinearPcs<E, Ch>>::commit(&pcs, witness, &mut ch).unwrap();
    let commit_ns = t.elapsed().as_nanos();
    let t = Instant::now();
    bind(&mut ch, &points[0], expected);
    let mut proof = pcs.open_at(data, &protocol, &points, &mut ch).unwrap();
    let open_ns = t.elapsed().as_nanos();
    assert_eq!(proof.evals.len(), 1);
    assert_eq!(proof.evals[0].current(), &[expected]);
    assert!(proof.evals[0].next().is_empty());
    let (first_verify_ns, verify_ns) = crate::affinity::serial(|| {
        let mut first_verify_ns = 0;
        let start_verify = Instant::now();
        for j in 0..REPS {
            let mut v = empty.clone();
            observe_commitment::<F, _, _>(&mut v, commitment.clone());
            bind(&mut v, &points[0], expected);
            let evals = pcs
                .verify_at(&commitment, black_box(&proof), &protocol, &points, &mut v)
                .unwrap();
            assert_eq!(evals[0].current(), &[expected]);
            if j == 0 {
                first_verify_ns = start_verify.elapsed().as_nanos();
            }
        }
        let verify_ns = start_verify.elapsed().as_nanos() / REPS;
        (first_verify_ns, verify_ns)
    });
    let cm_bytes = postcard::to_allocvec(&commitment).unwrap().len();
    let whir_bytes = postcard::to_allocvec(&proof.whir).unwrap().len();
    let pcs_bytes = postcard::to_allocvec(&proof).unwrap().len();
    let total_bytes = cm_bytes + whir_bytes;
    let inclusive_bytes = cm_bytes + pcs_bytes;
    proof.evals[0] = OpeningBatch::new(vec![expected + E::ONE], vec![]);
    let mut v = empty;
    observe_commitment::<F, _, _>(&mut v, commitment.clone());
    bind(&mut v, &points[0], expected);
    assert!(
        pcs.verify_at(&commitment, &proof, &protocol, &points, &mut v)
            .is_err()
    );
    let total_ns = commit_ns + open_ns;
    println!(
        "setup_ns={setup_ns} public_eval_ns={eval_ns} commit_ns={commit_ns} open_ns={open_ns} total_ns={total_ns} first_verify_ns={first_verify_ns} verify_ns={verify_ns} verify_reps={REPS} cm_bytes={cm_bytes} whir_bytes={whir_bytes} total_bytes={total_bytes} inclusive_bytes={inclusive_bytes} tamper=rejected"
    );
}
