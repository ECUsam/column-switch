//! Cross-check the full table against unrelated, scalar reference arithmetic.
use column_switch::{Pcs, Profile, DIM, LEN, MODULUS};

fn reference(table: &[u64], point: &[u64; DIM]) -> u64 {
    let mut t = table.to_vec();
    let q = u128::from(MODULUS);
    for &r in point.iter().rev() {
        for j in 0..t.len() / 2 {
            let a = u128::from(t[2 * j]);
            let b = u128::from(t[2 * j + 1]);
            t[j] = ((a + ((q + b - a) % q) * u128::from(r)) % q) as u64;
        }
        t.truncate(t.len() / 2);
    }
    t[0]
}

#[test]
fn two_openings_match_reference_and_reject_mixed_transcripts() {
    let mut s = 0x7694c67df7512a23_u64;
    let mut next = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s % MODULUS
    };
    let table: Vec<_> = (0..LEN).map(|_| next()).collect();
    let pcs = Pcs::with_profile(2607, Profile::Low512);
    let state = pcs.commit(&table).unwrap();
    let cm = state.commitment();
    let z = std::array::from_fn(|_| next());
    let point = z.map(|x| [x, 0, 0]);
    let (y, proof) = state.open(&point).unwrap();
    assert_eq!(y, [reference(&table, &z), 0, 0]);
    let index = 734_561;
    let bool_point = std::array::from_fn(|j| [((index >> (DIM - 1 - j)) & 1) as u64, 0, 0]);
    let (value, second) = state.open(&bool_point).unwrap();
    assert_eq!(value, [table[index], 0, 0]);
    drop(state);
    let verifier = Pcs::with_profile(2607, Profile::Low512);
    assert!(verifier.verify(&cm, &point, y, &proof));
    assert!(verifier.verify(&cm, &bool_point, value, &second));
    assert!(!verifier.verify(&cm, &point, y, &second));
    let mut changed = cm;
    changed[32] ^= 1;
    assert!(!verifier.verify(&changed, &point, y, &proof));
    for i in [0, 1488, 1544, proof.len() / 2, proof.len() - 1] {
        let mut corrupt = proof.clone();
        corrupt[i] ^= 1;
        assert!(!verifier.verify(&cm, &point, y, &corrupt));
    }
}
