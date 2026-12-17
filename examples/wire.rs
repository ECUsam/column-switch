//! Simple commitment + proof distribution under independent uniform draws.
//! The unit is 32 bytes, apart from a fixed 4072 bytes. There is no sampling.
type Law = Vec<f64>;
const FIXED: usize = 4072;
const CAP: usize = 96 * 1024;

fn add_product(dst: &mut Law, a: &Law, b: &Law, offset: usize, weight: f64) {
    let len = a.len() + b.len() - 1 + offset;
    if dst.len() < len {
        dst.resize(len, 0.);
    }
    for (i, &x) in a.iter().enumerate() {
        if x == 0. {
            continue;
        }
        let w = x * weight;
        for (v, &y) in dst[offset + i..].iter_mut().zip(b) {
            *v += w * y;
        }
    }
}

fn product(a: &Law, b: &Law) -> Law {
    let mut law = Vec::new();
    add_product(&mut law, a, b, 0, 1.);
    law
}

fn tree(height: usize, draws: usize, width: usize) -> Vec<Law> {
    let mut leaf = vec![0.; width + 1];
    leaf[width] = 1.;
    let mut prev = vec![leaf; draws + 1];
    prev[0] = vec![1.];
    for _ in 0..height {
        let mut next = vec![vec![1.]];
        for s in 1..=draws {
            let mut law = vec![];
            let mut mass = 2f64.powi(-(s as i32));
            // Pair l and s-l by symmetry. Exactly one occupied child costs
            // one sibling digest. A repeated leaf is transmitted once.
            for l in 0..=s / 2 {
                let weight = if 2 * l == s { mass } else { 2. * mass };
                add_product(
                    &mut law,
                    &prev[l],
                    &prev[s - l],
                    usize::from(l == 0),
                    weight,
                );
                mass *= (s - l) as f64 / (l + 1) as f64;
            }
            next.push(law);
        }
        prev = next;
    }
    prev
}

fn max_units(height: usize, s: usize, width: usize) -> usize {
    // The upper bound min(2^j,s) at every depth j is jointly attainable.
    2 + (1..height).map(|j| s.min(1 << j)).sum::<usize>() + (width - 1) * s
}

fn quantile(law: &Law, target: f64) -> usize {
    let mut cdf = 0.;
    for (i, p) in law.iter().enumerate() {
        cdf += p;
        if cdf >= target {
            return FIXED + 32 * i;
        }
    }
    unreachable!()
}

fn main() {
    let heads = tree(18, 82, 8);
    let t1 = tree(15, 57, 6);
    let t2 = tree(14, 30, 6);
    let t3 = tree(13, 20, 6);
    println!("s0,s1,s2,s3,mean_kib,fit_96,p50_bytes,p95_bytes,p99_bytes,max_bytes");
    // All schedules within two increments of the smallest permitted counts,
    // plus the historical 82-draw comparator.
    for s in [78, 79, 80, 82] {
        for a in 55..=57 {
            for b in 28..=30 {
                for c in 18..=20 {
                    if s + a + b + c > 181 && (s, a, b, c) != (82, 55, 28, 19) {
                        continue;
                    }
                    let tail = product(&product(&t1[a], &t2[b]), &t3[c]);
                    let tail_max = max_units(15, a, 6) + max_units(14, b, 6) + max_units(13, c, 6);
                    let law = product(&heads[s], &tail);
                    let sum = law.iter().sum::<f64>();
                    assert!((sum - 1.).abs() < 1e-11);
                    let mean = FIXED as f64
                        + 32.
                            * law
                                .iter()
                                .enumerate()
                                .map(|(i, v)| i as f64 * v)
                                .sum::<f64>();
                    let prob = law[..=(CAP - FIXED) / 32].iter().sum::<f64>();
                    let worst = FIXED + 32 * (tail_max + max_units(18, s, 8));
                    assert_eq!(worst, FIXED + 32 * (law.len() - 1));
                    println!(
                        "{s},{a},{b},{c},{:.9},{prob:.10},{},{},{},{worst}",
                        mean / 1024.,
                        quantile(&law, 0.5),
                        quantile(&law, 0.95),
                        quantile(&law, 0.99)
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn two_leaves_with_replacement() {
        let laws = tree(1, 2, 6);
        assert_eq!(laws[2][7], 0.5);
        assert_eq!(laws[2][12], 0.5);
        assert_eq!(max_units(1, 2, 6), 12);
    }
}
