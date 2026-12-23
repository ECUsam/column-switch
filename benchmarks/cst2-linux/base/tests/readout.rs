//! Algebraic extraction on the first k+2r+1 registered matches of g1.
//! This reference intentionally lives outside the timed PCS binaries.
//! The theorem supplies existence on the entire match set when it is large.
//! Logging and scanning the ideal oracles are not part of this function.
use column_switch31::field::{E, F, P};

const K: usize = 1024;
const R: usize = if cfg!(feature = "large-tail") {
    359
} else {
    271
};
const DOMAIN: u64 = if cfg!(feature = "large-tail") {
    32768
} else {
    16384
};
const M: usize = K + R;
const S: usize = M + R + 1;
const ROWS: usize = 96;
#[inline]
fn add(a: u32, b: u32) -> u32 {
    (a + b).min((a + b).wrapping_sub(P))
}
#[inline]
fn sub(a: u32, b: u32) -> u32 {
    add(a, P - b)
}
#[inline]
fn mul(a: u32, b: u32) -> u32 {
    (a as u64 * b as u64 % P as u64) as u32
}
fn inv(a: u32) -> u32 {
    assert_ne!(a, 0);
    F(a, 0).pow(P as u64 - 2).0
}
fn eval(poly: &[u32], x: u32) -> u32 {
    poly.iter().rev().fold(0, |a, &b| add(mul(a, x), b))
}

// Each row of the denominator constraints is a shifted set of moments.
// Echelon rows are normalized at their first nonzero entry.
fn denominator(x: &[u32], words: &[Vec<u32>], bary: &[u32]) -> Option<Vec<u32>> {
    let mut basis: Vec<Option<Vec<u32>>> = vec![None; R + 1];
    let mut rank = 0;
    for word in words {
        let mut moments = vec![0; 2 * R + 1];
        for ((&a, &b), &w) in x.iter().zip(word).zip(bary) {
            let mut m = mul(b, w);
            for y in &mut moments {
                *y = add(*y, m);
                m = mul(m, a);
            }
        }
        for j in 0..=R {
            let mut line = moments[j..=j + R].to_vec();
            for i in 0..=R {
                let c = line[i];
                if c == 0 {
                    continue;
                }
                if let Some(row) = &basis[i] {
                    for h in i..=R {
                        line[h] = sub(line[h], mul(c, row[h]));
                    }
                } else {
                    let v = inv(c);
                    for e in &mut line[i..] {
                        *e = mul(*e, v);
                    }
                    basis[i] = Some(line);
                    rank += 1;
                    break;
                }
            }
        }
        // Subsequent rows are checked by testing the interpolated degrees.
        if rank >= R {
            break;
        }
    }
    let free = basis.iter().position(Option::is_none)?;
    let mut d = vec![0; free + 1];
    d[free] = 1;
    for i in (0..free).rev() {
        let row = basis[i].as_ref()?;
        d[i] = (i + 1..=free).fold(0, |t, j| sub(t, mul(row[j], d[j])));
    }
    Some(d)
}

// Inputs are distinct field points and their 96 rows in prime coordinates.
fn read_prefix(x: &[u32], words: &[Vec<u32>]) -> Option<(Vec<u32>, Vec<E>)> {
    if x.len() != S
        || words.len() != ROWS
        || x.iter().any(|&v| v >= P)
        || words
            .iter()
            .any(|r| r.len() != S || r.iter().any(|&v| v >= P))
    {
        return None;
    }
    let mut product = vec![0; S + 1];
    product[0] = 1;
    for (i, &a) in x.iter().enumerate() {
        for j in (1..=i + 1).rev() {
            product[j] = sub(product[j - 1], mul(a, product[j]));
        }
        product[0] = sub(0, mul(a, product[0]));
    }
    let mut basis = Vec::with_capacity(S);
    let mut bary = Vec::with_capacity(S);
    for &a in x {
        let mut l = vec![0; S];
        l[S - 1] = 1;
        for i in (1..S).rev() {
            l[i - 1] = add(product[i], mul(a, l[i]));
        }
        let slope = eval(&l, a);
        if slope == 0 {
            return None;
        }
        bary.push(inv(slope));
        basis.push(l);
    }
    let d = denominator(x, words, &bary)?;
    let degree = d.len() - 1;
    for (w, &a) in bary.iter_mut().zip(x) {
        *w = mul(*w, eval(&d, a));
    }
    let mut answer = vec![[0u32; 6]; 16 * K];
    for (row, word) in words.iter().enumerate() {
        let mut p = vec![0; S];
        for ((l, &w), &v) in basis.iter().zip(&bary).zip(word) {
            let c = mul(w, v);
            for (a, &b) in p.iter_mut().zip(l) {
                *a = add(*a, mul(c, b));
            }
        }
        if p[M..].iter().any(|&y| y != 0) {
            return None;
        }
        // Monic division, followed by truncation and the inverse transpose.
        for j in (degree..M).rev() {
            let q = p[j];
            let e = j - degree;
            if e < K {
                answer[(row / 6) * K + 32 * (e % 32) + e / 32][row % 6] = q;
            }
            for (a, &b) in p[e..=j].iter_mut().zip(&d) {
                *a = sub(*a, mul(q, b));
            }
        }
    }
    Some((
        d,
        answer
            .into_iter()
            .map(|[a, b, c, d, e, f]| E(F(a, b), F(c, d), F(e, f)))
            .collect(),
    ))
}

#[test]
fn extracts_96_proper_fraction_rows() {
    let root = F(F::GEN, 0).pow((P as u64 - 1) / DOMAIN);
    let x: Vec<_> = (0..S).map(|i| root.pow(i as u64).0).collect();
    let mut d = vec![0; R + 1];
    d[R] = 1;
    d[1] = P - F::NR; // X*(X^(R-1) - NR) has no zero here as R-1 is even.
    let recip: Vec<_> = x.iter().map(|&a| inv(eval(&d, a))).collect();
    let coeff = |row: usize, j: usize| ((j * 487 + row * 811 + row * j * 19 + 7) as u32) % P;
    // First remainder is 1, forcing the full degree-R denominator.
    let words: Vec<Vec<u32>> = (0..ROWS)
        .map(|i| {
            let q: Vec<_> = (0..K).map(|j| coeff(i, j)).collect();
            x.iter()
                .zip(&recip)
                .map(|(&a, &b)| add(eval(&q, a), mul(b, add(1, mul(a, i as u32)))))
                .collect()
        })
        .collect();
    let (found, values) = read_prefix(&x, &words).unwrap();
    assert_eq!(found, d);
    for (i, y) in values.into_iter().enumerate() {
        let j = i % K;
        let f = |b| coeff((i / K) * 6 + b, j / 32 + 32 * (j % 32));
        assert_eq!(y, E(F(f(0), f(1)), F(f(2), f(3)), F(f(4), f(5))));
    }
}
