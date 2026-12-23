//! Fresh witnesses allow two full-extension openings of the same commitment.
use column_switch31::{
    evaluate,
    field::{E, F, P},
    rational::{Parameters, MAX_TOTAL},
    Timings, CM_BYTES, N,
};
#[test]
fn extension_and_canonical_frames() {
    let tag = [0x43; 32];
    let pp = Parameters::new(tag);
    let verifier = Parameters::verifier(tag);
    let wrong = Parameters::verifier([0x44; 32]);
    assert_eq!(verifier.pp_bytes(), 0);
    let raw = cfg!(feature = "raw32");
    let six = cfg!(feature = "six");
    let large = cfg!(feature = "large-tail");
    let caps = [[80901, 77966, 86309, 83374], [82364, 79356, 87868, 84860]];
    assert_eq!(
        pp.max_bytes(),
        caps[raw as usize][(six as usize) * 2 + large as usize]
    );
    let width = |n: usize| 4 * n - if raw { 0 } else { n / 8 };
    let first = width(768);
    let end = first + 32 + width(if large { 1383 } else { 1295 });
    let mut v: Vec<u32> = (0..N as u64)
        .map(|j| ((j * j + 13 * j + 1234) % P as u64) as u32)
        .collect();
    v[N / 2] = P;
    assert!(pp.commit(&v, &mut Timings::default()).is_none());
    v[N / 2] = P - 1;
    let mut saved = None;
    for it in 0..2 {
        let r: Vec<_> = (0..20u32)
            .map(|i| E(F(i + it, 2 * i + 1), F(3 + i, 4 + i), F(5 + i, 6 + i)))
            .collect();
        let value = evaluate(&v, &r).unwrap();
        let mut tm = Timings::default();
        let mut c = pp.commit(&v, &mut tm).unwrap();
        let cm = *c.bytes();
        if let Some(old) = saved {
            assert_eq!(old, cm);
        }
        saved = Some(cm);
        assert!(pp.open(&mut c, &r, value + E::ONE, &mut tm).is_none());
        let proof = pp.open(&mut c, &r, value, &mut tm).unwrap();
        assert!(pp.open(&mut c, &r, value, &mut tm).is_none());
        assert_eq!(tm.gates.len(), 2);
        assert_eq!(tm.gates[0].offset, end);
        assert!(proof.len() + CM_BYTES <= MAX_TOTAL);
        assert!(verifier.verify(&cm, &r, value, &proof));
        assert!(pp.verify_parallel(&cm, &r, value, &proof));
        assert!(!wrong.verify(&cm, &r, value, &proof));
        assert!(!verifier.verify(&cm, &r, value + E::ONE, &proof));
        let mut other = r.clone();
        other[12] += E::ONE;
        assert!(!verifier.verify(&cm, &other, value, &proof));
        let mut badcm = cm;
        badcm[56..60].copy_from_slice(&P.to_le_bytes());
        assert!(!verifier.verify(&badcm, &r, value, &proof));
        let a = tm.gates[0].offset;
        let b = tm.gates[1].offset;
        let g2 = b - width(1184);
        let h = g2 - width(192);
        let first_round = h - 9 * width(12);
        for j in [
            0,
            first,
            first + 32,
            a - 1,
            a,
            a + 8,
            first_round - 1,
            first_round,
            h,
            g2,
            b,
            b + 8,
            proof.len() - 5 * width(12) - 1,
            proof.len() - 1,
        ] {
            let mut buf = proof.clone();
            buf[j] ^= 1;
            assert!(!verifier.verify(&cm, &r, value, &buf), "byte {j}");
            assert!(!verifier.verify(&cm, &r, value, &proof[..j]));
        }
        for j in [0, first + 32, h, g2] {
            let mut buf = proof.clone();
            buf[j..j + 4].copy_from_slice(&P.to_le_bytes());
            assert!(!verifier.verify(&cm, &r, value, &buf));
        }
        if !raw {
            for j in [a - 1, first_round + width(12) - 1, proof.len() - 1] {
                let mut buf = proof.clone();
                buf[j] |= 0x80;
                assert!(
                    !verifier.verify(&cm, &r, value, &buf),
                    "nonzero padding at {j}"
                );
            }
        }
        let uncompressed = pp.canonical_opening(&cm, &r, value, &proof).unwrap();
        if raw {
            assert_eq!(uncompressed, proof);
        } else {
            assert!(uncompressed.len() > proof.len());
            assert!(!pp.verify(&cm, &r, value, &uncompressed));
        }
        let mut buf = proof;
        buf.push(0);
        assert!(!verifier.verify(&cm, &r, value, &buf));
    }
}
