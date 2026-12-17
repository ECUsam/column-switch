//! Compare full and on-demand verification, including the two encodings
//! of the same indexed transcript.
use column_switch::{Pcs, Profile, Verifier, DIM, LEN, MODULUS};
use std::process::Command;

#[test]
fn indexed_transcripts_and_wire_formats() {
    let seed = 2600;
    let profiles = [
        Profile::Indexed,
        Profile::Delta,
        Profile::Delta56,
        Profile::Delta78,
    ];
    let verifiers = profiles.map(|profile| Verifier::new(seed, profile));
    let ids = verifiers.each_ref().map(Verifier::configuration_id);
    assert_eq!(ids[0], ids[1]);
    assert_ne!(ids[0], ids[2]);
    assert_ne!(ids[0], ids[3]);
    assert_ne!(ids[2], ids[3]);
    let other = Verifier::new(seed + 1, Profile::Delta);
    assert_ne!(other.configuration_id(), ids[1]);
    let data: Vec<u64> = (0..LEN as u64).collect();
    let point = [[7, 0, 0]; DIM];
    let mut openings = Vec::new();
    for (i, profile) in profiles.into_iter().enumerate() {
        let pcs = Pcs::with_profile(seed, profile);
        let lean = &verifiers[i];
        assert_eq!(pcs.configuration_id(), ids[i]);
        assert!(lean.parameter_bytes() < pcs.parameter_bytes());
        let state = pcs.commit(&data).unwrap();
        let cm = state.commitment();
        let (y, proof) = state.open(&point).unwrap();
        assert_eq!(y, [7340025, 0, 0]);
        assert!(pcs.verify(&cm, &point, y, &proof));
        for (j, verifier) in verifiers.iter().enumerate() {
            assert_eq!(verifier.verify(&cm, &point, y, &proof), i == j);
        }
        assert!(!other.verify(&cm, &point, y, &proof));
        assert!(!lean.verify(&cm[..55], &point, y, &proof));
        assert!(!lean.verify(&cm, &point, [0; 3], &proof));
        assert!(!lean.verify(&cm, &point, [MODULUS, 0, 0], &proof));
        let mut wrong = point;
        wrong[0][1] = 1;
        assert!(!lean.verify(&cm, &wrong, y, &proof));
        for offset in [0, proof.len() / 2, proof.len() - 289, proof.len() - 1] {
            let mut changed = proof.clone();
            changed[offset] ^= 1;
            assert!(!lean.verify(&cm, &point, y, &changed));
            assert!(!lean.verify(&cm, &point, y, &proof[..offset]));
        }
        let mut trailing = proof.clone();
        trailing.push(0);
        assert!(!lean.verify(&cm, &point, y, &trailing));
        openings.push((cm, proof));
    }
    let (cm, long) = &openings[0];
    let (cm_delta, short) = &openings[1];
    assert_eq!(cm, cm_delta);
    // Each unique final index saves exactly one cubic extension element.
    let saved = long.len() - short.len();
    assert_eq!(saved % 24, 0);
    assert!((1..=19).contains(&(saved / 24)));
    // The last six quadratics demonstrate identical post-authentication FS.
    assert_eq!(&long[long.len() - 288..], &short[short.len() - 288..]);
}

#[test]
fn indexed_cli_rejects_other_hashes() {
    for profile in ["indexed", "delta", "delta56", "delta78"] {
        let run = |args: &[&str], hash: &str| {
            Command::new(env!("CARGO_BIN_EXE_column-switch"))
                .env("COL_HASH", hash)
                .args(["--profile", profile])
                .args(args)
                .output()
                .unwrap()
        };
        let invalid = run(&["--hash", "blake3", "info"], "sha256");
        assert_eq!(invalid.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&invalid.stderr).contains("sha256"));
        assert_eq!(run(&["info"], "blake3").status.code(), Some(2));
    }
}

#[test]
fn extension_valued_point_and_random_input() {
    // Choose an arbitrary background function of the lower 19 bits and
    // add 13 at high bit one. Boolean lower coordinates isolate one entry.
    let mut x = 571349u64;
    let mut table: Vec<u64> = (0..LEN / 2)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x % (MODULUS - 13)
        })
        .collect();
    table.extend((0..LEN / 2).map(|i| table[i] + 13).collect::<Vec<_>>());
    let index = 123456;
    let mut z = std::array::from_fn(|i| [((index >> (DIM - 1 - i)) & 1) as u64, 0, 0]);
    z[0] = [1, 2, MODULUS - 1];
    let pcs = Pcs::with_profile(19051, Profile::Delta56);
    let state = pcs.commit(&table).unwrap();
    let (y, proof) = state.open(&z).unwrap();
    assert_eq!(y, [table[index] + 13, 26, MODULUS - 13]);
    let v = Verifier::new(19051, Profile::Delta56);
    assert_eq!(v.parameter_bytes(), 748288);
    assert_eq!(pcs.parameter_bytes(), 25422592);
    assert!(v.verify(&state.commitment(), &z, y, &proof));
    assert!(pcs.verify(&state.commitment(), &z, y, &proof));
}
