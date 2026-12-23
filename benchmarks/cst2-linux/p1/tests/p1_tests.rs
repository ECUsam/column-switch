//! Exercise both profiles end to end with general extension-valued openings.
use column_switch31::{
    evaluate,
    field::{E, F, P},
    p1::{Kind, Parameters, P1_CM},
    Timings, N,
};

fn exercise(kind: Kind) {
    let pp = Parameters::new([91; 32], kind);
    let mut tm = Timings::default();
    let mut x: Vec<u32> = (0..N)
        .map(|i| ((i as u64 * 183074329 + 17) % P as u64) as u32)
        .collect();
    x[N - 1] = P;
    assert!(pp.commit(&x, &mut tm).is_none());
    x[N - 1] = P - 1;
    let c = pp.commit(&x, &mut tm).unwrap();
    let r: Vec<_> = (1..=20)
        .map(|i| E(F(i, i * i), F(i * 7, P - i), F(3, i + 19)))
        .collect();
    let v = evaluate(&x, &r).unwrap();
    let proof = pp.open(&c, &r, v, &mut tm).unwrap();
    assert_eq!(tm.gates.len(), 2);
    assert!(pp.verify(c.bytes(), &r, v, &proof));
    assert_eq!(c.bytes().len(), P1_CM);
    assert!(proof.len() + P1_CM <= pp.max_bytes());
    assert!(!pp.verify(c.bytes(), &r, v + E::ONE, &proof));
    let mut r2 = r.clone();
    r2[9] += E::ONE;
    assert!(!pp.verify(c.bytes(), &r2, v, &proof));
    assert!(pp.open(&c, &r, v + E::ONE, &mut tm).is_none());
    let other = Parameters::new([92; 32], kind);
    assert!(!other.verify(c.bytes(), &r, v, &proof));
    assert!(other.open(&c, &r, v, &mut tm).is_none());
    let mut bad = *c.bytes();
    bad[32..36].copy_from_slice(&P.to_le_bytes());
    assert!(!pp.verify(&bad, &r, v, &proof));
    assert!(!pp.verify(&bad[1..], &r, v, &proof));
    for i in [
        0,
        46,
        47,
        78,
        79,
        47 + 32 + 4844 - 1,
        tm.gates[0].offset,
        tm.gates[0].offset + 8,
        proof.len() / 2,
        tm.gates[1].offset,
        tm.gates[1].offset + 8,
        proof.len() - 1,
    ] {
        let mut p = proof.clone();
        p[i] ^= 128;
        assert!(!pp.verify(c.bytes(), &r, v, &p), "byte {i}");
    }
    for i in [0, 46, 47, 79, 78 + 4844, proof.len() / 2, proof.len() - 1] {
        assert!(!pp.verify(c.bytes(), &r, v, &proof[..i]));
    }
    let mut p = proof.clone();
    p.push(0);
    assert!(!pp.verify(c.bytes(), &r, v, &p));
    // A Boolean point checks the MSB convention without evaluate().
    let i = 18735;
    let b: Vec<_> = (0..20)
        .rev()
        .map(|j| E::from_u32(((i >> j) & 1) as u32))
        .collect();
    let y = E::from_u32(x[i]);
    let proof2 = pp.open(&c, &b, y, &mut tm).unwrap();
    assert!(pp.verify(c.bytes(), &b, y, &proof2));
    assert!(!pp.verify(c.bytes(), &r, v, &proof2));
}
#[test]
fn eaa_roundtrip() {
    exercise(Kind::Eaa)
}
#[test]
fn taylor_roundtrip() {
    exercise(Kind::Taylor)
}
