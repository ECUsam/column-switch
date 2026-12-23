use column_switch31::{
    evaluate,
    field::{E, F, P},
    Profile, Public, Tape, Timings, Verifier, CM_BYTES, N,
};
use sha3::{Digest, Sha3_256};

const DRAWS: [usize; 3] = [108, 41, 32];
const GATES: [u64; 3] = [8083118338527113, 4047105660233115, 13428962011874402];

#[test]
fn hybrid_setup_and_layout() {
    let seed = [17; 32];
    let pp = Public::new(seed, Profile::Hybrid);
    assert_eq!(Profile::Hybrid.schedule(), (DRAWS, GATES));
    assert_eq!(CM_BYTES, 80);
    assert_eq!(pp.max_bytes(), 103_528);

    // Pin the domain, the two tap counts, and the complete schedule.
    let mut digest = Sha3_256::new();
    digest.update(b"/hybrid3-v1/rs-mother/");
    digest.update(19u32.to_le_bytes());
    digest.update(15u32.to_le_bytes());
    digest.update(b"ColumnSwitch31/v4/wide32x16384/34-34/trace/terminal256/anchor2");
    for v in [P, F::NR, E::C.0, E::C.1] {
        digest.update(v.to_le_bytes());
    }
    let blake = std::env::var("COL_HASH").as_deref() == Ok("blake3");
    digest.update([u8::from(blake), 1, 16]);
    for n in [65536u32, 32768, 8192] {
        digest.update(n.to_le_bytes());
    }
    digest.update(seed);
    for count in DRAWS {
        digest.update((count as u32).to_le_bytes());
    }
    for threshold in GATES {
        digest.update(threshold.to_le_bytes());
    }
    let expected: [u8; 32] = digest.finalize().into();
    assert_eq!(pp.id(), expected);
    assert_ne!(Public::new(seed, Profile::ShortRS).id(), pp.id());
}

#[test]
fn hybrid_open_and_verify_extension_point() {
    let seed = [71; 32];
    let pp = Public::new(seed, Profile::Hybrid);
    let lean = Verifier::new(seed, Profile::Hybrid);
    let mut tm = Timings::default();
    let mut tape = Tape::new(b"wide/test/point");
    let input: Vec<_> = (0..N).map(|i| (i as u64 * 71 % P as u64) as u32).collect();
    let point = tape.vector(20);
    let value = evaluate(&input, &point).unwrap();
    let mut cm = pp.commit(&input, &mut tm).unwrap();
    assert!(pp.open(&mut cm, &point, value + E::ONE, &mut tm).is_none());
    let proof = pp.open(&mut cm, &point, value, &mut tm).unwrap();
    assert!(pp.open(&mut cm, &point, value, &mut tm).is_none());
    assert_eq!(
        tm.gates.iter().map(|x| x.threshold).collect::<Vec<_>>(),
        GATES
    );
    assert!(proof.len() + CM_BYTES <= pp.max_bytes());
    let check = |commitment: &[u8], bytes: &[u8], expected: bool| {
        assert_eq!(pp.verify(commitment, &point, value, bytes), expected);
        assert_eq!(
            pp.verify_parallel(commitment, &point, value, bytes),
            expected
        );
        assert_eq!(lean.verify(commitment, &point, value, bytes), expected);
    };
    check(cm.bytes(), &proof, true);
    for mode in 0..4 {
        assert!(pp.timed_verify(cm.bytes(), &point, value, &proof, mode, &mut [0; 5]));
    }
    // A missing, altered or noncanonical second anchor is rejected.
    check(&cm.bytes()[..56], &proof, false);
    let mut bad = *cm.bytes();
    bad[56] ^= 1;
    check(&bad, &proof, false);
    bad[56..60].copy_from_slice(&P.to_le_bytes());
    check(&bad, &proof, false);
    let mut altered = proof.clone();
    altered[96 * 24] ^= 1;
    check(cm.bytes(), &altered, false);
    for n in [0, 96 * 24, 128 * 24 - 1, proof.len() - 1] {
        check(cm.bytes(), &proof[..n], false);
    }
    altered.clone_from(&proof);
    altered.push(0);
    check(cm.bytes(), &altered, false);
    altered.resize(pp.max_bytes() - CM_BYTES + 1, 0);
    check(cm.bytes(), &altered, false);
}
