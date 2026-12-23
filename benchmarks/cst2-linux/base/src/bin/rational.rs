//! One fresh process per sample. SplitMix64 is used for workloads only.
use column_switch31::{
    evaluate,
    field::{E, F, NAME, P},
    rational::Parameters,
    Timings, N,
};
use sha2::{Digest, Sha256};
use std::time::Instant;
#[path = "../affinity.rs"]
mod affinity;
fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.get(1).map(String::as_str), Some("rational"));
    let seed = args.get(2).map(|x| x.parse().unwrap()).unwrap_or(2600u64);
    let reps = args.get(3).map(|x| x.parse().unwrap()).unwrap_or(21u32);
    let random = args.get(4).map(String::as_str).unwrap_or("random") == "random";
    assert!(reps > 0);
    let mut state = seed;
    let mut next = || loop {
        state = state.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = state;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^= x >> 31;
        let p = P as u64;
        if x >= p.wrapping_neg() % p {
            break (x % p) as u32;
        }
    };
    let input: Vec<_> = (0..N)
        .map(|i| if random { next() } else { i as u32 })
        .collect();
    let point: Vec<_> = (0..20)
        .map(|_| {
            if random {
                E::from_u32(next())
            } else {
                E::from_u32(7)
            }
        })
        .collect();
    // Digest the full workload and the base-field evaluation point outside the timer.
    {
        let mut fixture = Vec::with_capacity((N + 20) * 4);
        for &x in &input {
            fixture.extend_from_slice(&x.to_le_bytes());
        }
        for &x in &point {
            let E(F(y, _), _, _) = x;
            assert_eq!(x, E::from_u32(y));
            fixture.extend_from_slice(&y.to_le_bytes());
        }
        println!("fixture_sha256={:x}", Sha256::digest(&fixture));
    }
    let mut id = [0u8; 32];
    id[..8].copy_from_slice(&seed.to_le_bytes());
    let cfg = column_switch31::rational::CONFIGURATION;
    println!(
        "config={} n0={} n1={} s0={} s1={} terms={} wire_bits={}",
        cfg.name, cfg.head, cfg.tail, cfg.queries[0], cfg.queries[1], cfg.terms, cfg.bits
    );
    let mut tm = Timings::default();
    let value = evaluate(&input, &point).unwrap();
    let E(F(a, b), F(c, d), F(e, f)) = value;
    assert_eq!(value, E::from_u32(a));
    println!(
        "public_value={a} edge={},{},{}",
        input[0],
        input[N / 2],
        input[N - 1]
    );
    println!("field={NAME} seed={seed} profile=Rational workers={} random={random} value={a},{b},{c},{d},{e},{f}",rayon::current_num_threads());
    let start = Instant::now();
    let pp = Parameters::new(id);
    let setup = start.elapsed().as_nanos();
    let start = Instant::now();
    let mut cm = pp.commit(&input, &mut tm).unwrap();
    let commit = start.elapsed().as_nanos();
    let head = tm.encode_ns;
    let hash = tm.tree_ns;
    let start = Instant::now();
    let proof = pp.open(&mut cm, &point, value, &mut tm).expect("claim");
    let open = start.elapsed().as_nanos();
    let verify = affinity::serial(|| {
        let start = Instant::now();
        for _ in 0..reps {
            assert!(
                pp.verify(cm.bytes(), &point, value, std::hint::black_box(&proof)),
                "honest opening"
            )
        }
        start.elapsed().as_nanos() / reps as u128
    });
    #[cfg(feature = "profile-verify")]
    {
        use column_switch31::rational::{take_profile, STAGES};
        for (stage, total) in STAGES.into_iter().zip(take_profile()) {
            print!("stage_{stage}={} ", total / reps as u128);
        }
        println!();
    }
    let start = Instant::now();
    let lean = Parameters::verifier(id);
    let lsetup = start.elapsed().as_nanos();
    let start = Instant::now();
    assert!(lean.verify(cm.bytes(), &point, value, &proof));
    let first = start.elapsed().as_nanos();
    println!(
        "lean_setup_ns={lsetup} lean_verify_ns={first} lean_bytes={}",
        lean.pp_bytes()
    );
    let start = Instant::now();
    for _ in 0..reps {
        assert!(pp.verify_parallel(cm.bytes(), &point, value, std::hint::black_box(&proof)));
    }
    println!(
        "parallel_verify_ns={}",
        start.elapsed().as_nanos() / reps as u128
    );
    let mut corrupt = proof.clone();
    let j = corrupt.len() / 2;
    corrupt[j] ^= 1;
    assert!(!pp.verify(cm.bytes(), &point, value, &corrupt));
    assert!(proof.len() + column_switch31::CM_BYTES <= pp.max_bytes());
    // Interoperability audit, always outside the timing intervals.
    let plain = pp
        .canonical_opening(cm.bytes(), &point, value, &proof)
        .unwrap();
    println!(
        "canonical_hash={:x} canonical_bytes={} packed={} large_tail={} unfused={} copy_tail={}",
        Sha256::new()
            .chain_update(cm.bytes())
            .chain_update(&plain)
            .finalize(),
        plain.len() + column_switch31::CM_BYTES,
        !cfg!(feature = "raw32"),
        cfg!(feature = "large-tail"),
        cfg!(feature = "unfused"),
        cfg!(feature = "copy-tail")
    );
    let mut trials = 0u128;
    let mut time = 0;
    for (i, r) in tm.gates.iter().enumerate() {
        print!("pow_gate={i} challenge=");
        for x in r.challenge {
            print!("{x:02x}")
        }
        println!(
            " threshold={} nonce={} trials={} ns={}",
            r.threshold,
            r.nonce,
            r.nonce + 1,
            r.ns
        );
        trials += r.nonce as u128 + 1;
        time += r.ns;
    }
    println!(
        "pow_gates={} pow_trials={trials} pow_ns={time}",
        tm.gates.len()
    );
    println!("setup_ns={setup} public_bytes={} bench_commit_ns={commit} prove_ns={open} bench_verify_ns={verify} verify_reps={reps} total_bytes={} max_bytes={} tamper=rejected",pp.pp_bytes(),proof.len()+column_switch31::CM_BYTES,pp.max_bytes());
    println!("head_ns={head} head_tree_ns={hash} tails_ns={} tail_trees_ns={} direction_ns={} projection_ns={} transpose_ns={}",tm.encode_ns-head,tm.tree_ns-hash,tm.direction_ns,tm.project_ns,tm.transpose_ns);
    println!(
        "proof_hash={:x}",
        Sha256::new()
            .chain_update(cm.bytes())
            .chain_update(&proof)
            .finalize()
    );
}
