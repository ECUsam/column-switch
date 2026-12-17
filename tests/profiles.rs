use column_switch::{Pcs, Profile, DIM, LEN, MODULUS};
use sha2::{Digest, Sha256};

#[test]
fn release_profiles() {
    let profiles = [
        (
            Profile::Original82,
            "aad5c1d37cec8e12a61b46e61e93f71d7b98fbd587d866f75cd9490dbb593aed",
        ),
        (
            Profile::Main79,
            "84b6cb204fec6e7fba7e2215417cd95cbdb2b41319c8e97ec21fc1a2e1d63ff3",
        ),
        (
            Profile::Short78,
            "0e71c047e5ddaff93b0e0df0d9d3f137d33ece09dcf00d050f3da6f062f4f7c5",
        ),
    ];
    let verifiers = profiles.map(|(p, _)| Pcs::with_profile(2410, p));
    assert_eq!(
        Pcs::new(2410).configuration_id(),
        verifiers[0].configuration_id()
    );
    let data = (0..LEN as u64).collect::<Vec<_>>();
    let point = [[7, 0, 0]; DIM];
    for (i, pcs) in verifiers.iter().enumerate() {
        assert_eq!(pcs.parameter_bytes(), 25168640);
        let state = pcs.commit(&data).unwrap();
        let cm = state.commitment();
        let (y, proof) = state.open(&point).unwrap();
        assert_eq!(y, [7340025, 0, 0]);
        let sum = Sha256::new()
            .chain_update(cm)
            .chain_update(&proof)
            .finalize();
        assert_eq!(format!("{sum:x}"), profiles[i].1);
        for (j, v) in verifiers.iter().enumerate() {
            assert_eq!(v.verify(&cm, &point, y, &proof), i == j);
        }
        let mut altered = proof;
        altered[0] ^= 1;
        assert!(!pcs.verify(&cm, &point, y, &altered));
    }
}

#[test]
fn low512_multilinear_extension() {
    // At this index the multilinear basis weight is u (1-u) u^2.
    let mut data = vec![0; LEN];
    data[(LEN >> 1) | 1] = MODULUS - 1;
    let mut z = [[0; 3]; DIM];
    z[0] = [0, 1, 0];
    z[1] = [0, 1, 0];
    z[DIM - 1] = [0, 0, 1];
    let pcs = Pcs::with_profile(42, Profile::Low512);
    assert!(pcs.commit(&data[..LEN - 1]).is_none());
    let state = pcs.commit(&data).unwrap();
    let cm = state.commitment();
    let (y, mut proof) = state.open(&z).unwrap();
    assert_eq!(y, [MODULUS - 2, 2, 0]);
    assert!(pcs.verify(&cm, &z, y, &proof));
    assert!(!pcs.verify(&cm, &z, [0; 3], &proof));
    assert!(!pcs.verify(&cm[..55], &z, y, &proof));
    assert!(!pcs.verify(&cm, &z, y, &proof[..proof.len() - 1]));
    let mut wrong_point = z;
    wrong_point[2][0] = 1;
    assert!(!pcs.verify(&cm, &wrong_point, y, &proof));
    wrong_point[2][0] = MODULUS;
    assert!(!pcs.verify(&cm, &wrong_point, y, &proof));
    assert!(state.open(&wrong_point).is_none());
    proof.push(0);
    assert!(!pcs.verify(&cm, &z, y, &proof));
    data[0] = MODULUS;
    assert!(pcs.commit(&data).is_none());
}
