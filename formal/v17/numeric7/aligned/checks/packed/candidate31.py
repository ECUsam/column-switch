"""31-bit Column Switch parameter checks. Python 3.10+, standard library.

Run python -B candidate31.py. All checks use integers and fractions. Rounded
numbers are for display. This script performs zero implementation timings.
It checks finite inequalities, expected wire bytes and serial search work.
It does not implement field arithmetic or formally verify the proof.
Use --profile fast for a single schedule, --frontier for a bounded search.

Assumptions
-----------
One fixed profile and seed, independent ideal setup draws, full setup charged,
the paper's classical oracle experiment and the same addressed Merkle trees.
RS heads use an order-262144 multiplicative subgroup of F_p. The packed
profile keeps the [256,32] Vandermonde and ten paired layers. All tails
use [4f,4] Vandermonde bases, independent paired slopes and independent
mixed rows. M31 is retained only for the earlier abstract packed estimate.
All four coding matrices use q=p^2. The challenge field has Q=p^6 elements.
No characteristic-changing map to Goldilocks is used.

Pair adjacent rows of the original 32 x 32768 table over F_p into rows
of X over F_q in a fixed basis. Let e_i* be the two trace-dual basis elements.
For the low 15-variable weight f over F_Q, send both vectors
A_l = X (f raised coordinatewise to p^(-l)), l=0,1, plus b=Xh for the
anchor. Verify the raw high-row claim using the reconstructed row values
sum_l (e_i* A_l)^(p^l), by trace duality and inverse Frobenius on F_Q.
The anchor is a 19-variable evaluation of the packed table, with 4 high
bits. After all three vectors are fixed, draw a fresh row projection and
independent coefficients batching their three inner products. The candidate
uses the two-error bound 2/Q for a wrong parent and the same one-dimensional
residual argument using the independent anchor coefficient.

The three quartic direction vectors use 34, 34 and 27 independent seeds.
Reuse only the first 27 in batching, so the batch degree remains 28.
The joint-hit proof must extend to 34 pivots, the revised transcript must
be separated from previous versions, and field sampling must be uniform.
Security numbers below assume these adaptations, all paper lemmas and the
same global charging argument. No concrete hash security or CPU speed is
deduced. The opening point and evaluation are public and excluded from size.
"""

import argparse
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, factorial, isqrt, log2, prod

FIELDS = {"BabyBear": 2013265921, "KoalaBear": 2130706433, "M31": 2147483647}
N, K, H, C = 2**18, 2**128, 2**64, 2**256
Q_UP, LOG_Q, E = 2**62, F(309, 5), F(68, 25)
DELTA = tuple(F(1, 2*K)*v for v in (F(11, 16), 32, F(9, 16), F(9, 16)))
# row dimension, length, zero cap, strict list cap, threshold, direction count
TAILS = ((4096, 32768, 4486, 2426, 8192, 34),
         (512, 16384, 585, 36458, 1024, 34),
         (64, 8192, 79, 3754, 160, 27))
RS_T = 92714
PROFILES = {
    "small": ((73, 55, 28, 20), (42434728568001, 61912810871891, 252768709128434, 823091461296173)),
    "balanced": ((75, 56, 28, 20), (339150215033314, 247635824470756, 252768709128434, 823091461296173)),
    "compact": ((77, 58, 29, 21), (2705013593206451, 3948581153541897, 4033061561111760, 42407328622253156)),
    "fast": ((78, 58, 30, 21), (7611029118408539, 3948581153541897, 60930215699414710, 42407328622253156)),
    "turbo": ((79, 60, 30, 21), (21227016131974728, 59683673428290757, 60930215699414710, 42407328622253156)),
    "packed": ((82, 55, 28, 20), (69175750032460, 61912810871891, 252768709128434, 823091461296173)),
}
LENGTHS = (N,) + tuple(r[1] for r in TAILS)
WIDTHS = (16*8, 8*24, 8*24, 7*24)
FIXED_BYTES = 4*32 + 4*8 + 24*(1+3*16+24+64+12)


def log_up(x):
    """Round log2(x) up to a multiple of 1/1024 without logarithms."""
    x = F(x)**1024
    j = x.numerator.bit_length() - x.denominator.bit_length()
    return F(j if x <= F(2)**j else j+1, 1024)


def entropy_gap(n, W, r, c, b, m, dimension):
    """LHS minus RHS before the projection-load penalty."""
    s = r-1
    assert 0 < W <= n and c*m >= 1
    slope = F(s, r) - log_up(c*m)/(r*LOG_Q) - log_up(E*r*n/(s*W))/LOG_Q
    assert slope > 0
    return (W*slope - dimension - F(s*b*n, r*m)
            - (log_up(n)+160)/(r*LOG_Q))


def union_bound(exponent, count, threshold, rank):
    """Bound q^exponent * binom(count, threshold) * (2/q^rank)^threshold."""
    diff = exponent - rank*threshold
    assert diff < 0 and 0 < threshold <= count
    assert diff*LOG_Q + threshold*log_up(2*E*count/threshold) < -160


def merkle_bytes(n, samples, width):
    def occupied(nodes):
        return nodes*(1-F(nodes-1, nodes)**samples)

    assert 2**(n.bit_length()-1) == n
    siblings = sum(2*occupied(2**(i-1))-occupied(2**i) for i in range(1, n.bit_length()))
    return width*occupied(n) + 32*siblings


def worst_tree_bytes(n, samples, width):
    """Maximal bytes for any multiset of samples, including the leaf payloads."""
    assert n == 1 << (n.bit_length()-1) and 1 <= samples <= n and width >= 32
    occupied_parents = sum(min(2**j, samples) for j in range(n.bit_length()-1))
    return width*samples + 32*(1+occupied_parents-samples)


def packed_head(q, Q):
    """Vandermonde [256,32], ten shared-code paired layers."""
    b, Z, T = 2**56, 40500, 103300
    assert Q == q**3 and N == (256 << 10)
    moment = (q**32*(1+F(b-1, q))**256 * F(q+1, q-1)
              * (1+F(2*(b-1), q))**1280)
    # Round up before the 1024th power.
    shift = moment.numerator.bit_length()-moment.denominator.bit_length()-64
    assert shift > 0
    top = ceil(moment/(1 << shift))
    assert (top**1024 << ((165+shift)*1024)) < 1 << (56*(Z+1))
    assert T*T > N*Z
    # Johnson gives at most 304 messages. Use a strict cap, as in the paper.
    L = 1 + N*(T-Z)//(T*T-N*Z)
    assert L == 305 and 0 < L < q
    return projection(q, Q, L, Z, T, 2**55)


def tower(p):
    """Check irreducibility in the two deployed towers without Rust arithmetic."""
    nr, c, generator = ((11, (2, 0), 31) if p == FIELDS["BabyBear"]
                        else (3, (1, 1), 3))
    assert pow(nr, (p-1)//2, p) == p-1
    def mul(x, y):
        return ((x[0]*y[0]+nr*x[1]*y[1]) % p,
                (x[0]*y[1]+x[1]*y[0]) % p)
    e, t = (p*p-1)//3, (1, 0)
    assert e*3 == p*p-1
    while e:
        if e & 1:
            t = mul(t, c)
        e >>= 1
        c = mul(c, c)
    assert t != (1, 0) and mul(t, mul(t, t)) == (1, 0)
    return generator


def rs_head(p, q, Q):
    """An RS generator over F_p remains Vandermonde over both extensions."""
    assert q == p*p and Q == q**3 and (p-1) % N == 0
    # Check an order-N root exists concretely, independently of FFT layout.
    omega = pow(tower(p), (p-1)//N, p)
    assert pow(omega, N, p) == 1 and pow(omega, N//2, p) == p-1
    Z, T = 32768-1, RS_T
    assert T*T > N*Z
    L = 1 + N*(T-Z)//(T*T-N*Z)
    assert L == 2530 and comb(L, 2) < q
    return projection(q, Q, L, Z, T, 7*2**53)


def projection(q, Q, L, Z, T, m):
    sigma = 1-F(N-T, q)
    J, R = L//sigma, L*q/sigma
    assert J == L and m > N
    anc = F(20*comb(J, 2), Q) + 15*R**3/(Q*m*(m-1)*(m-N))
    proj = F(2*J+m, Q) + L/(sigma*q**4) + 2*R/Q**2
    assert K*max(anc, proj) < F(3, 8)
    print("  head Z, threshold, list cap:", Z, T, L)
    print("  scaled anchor, projection:", float(K*anc), float(K*proj))
    return max(anc, proj)


def tail_code(row, s, m, shift, v, z, t, b1, m1, d, cp, plane=None):
    """Check mother, projection-load, entropy and cluster bounds uniformly."""
    k, n, Z, size, T, _ = row
    f, j, r = n//k, k.bit_length()-1, s+1
    theta = F(v, 64)
    assert n == k*f and k == 2**j and 4*f <= 512
    assert s-1 <= theta <= s and Z < T <= n and comb(size, 2) < 2**61
    # A [4f,4] Vandermonde seed has any four rows independent.
    rho = ((160+2*log_up(3)+8*62+8*f*log_up(1+F(1, 2**shift))
            +4*f*(j-2)*log_up(1+F(2, 2**shift))) / (8*f*(LOG_Q-shift)))
    assert Q_UP**(s-1)*rho**d <= 1
    raw = 1 + 2**ceil(62*theta)*rho**d + sum(
        comb(d, u)*Q_UP**(s-u)*rho**(d-u) for u in range(1, s))
    assert raw <= cp
    load = 0
    if theta < s:
        J = n//z+1
        assert J < m and 0 < t < 1
        base = E*n*J/(2*z)*(rho+(1-rho)*t)**d
        assert base**z < t**k*F(1, 2**165)
        assert F(1, 2**165-1) < F(1, 2**164)
        load = ceil(F(n, J)+z*sum(F(1, i) for i in range(2, J+1)))
    # When theta=s the projection-load penalty vanishes identically.
    union_bound(k, n, Z, 1)
    W1 = b1*T-(b1-1)*Z
    gaps = [entropy_gap(n, W1, 2, 2*b1*b1, 1, m1, 2*k+b1-2)]
    b, bound = b1, m+b1*(m1-1)
    assert (s == 3) == bool(plane)
    if plane:
        b, m2, Z2, rank = plane
        assert b >= b1 and b-1 >= 2*(b1-2) and rank >= 2*Z2
        union_bound(2*k, n, Z2, 2)
        union_bound(2*(k+b-1), n*comb(b, 2), rank, 1)
        W2 = b*T-(b-1)*Z2-(b1-2)*(rank-2*Z2)
        gaps.append(entropy_gap(n, W2, 2, 2*b*b, 1, m2, 3*k+2*(b-3)))
        bound += b*(m2-1)
    gaps.insert(0, entropy_gap(n, T, r, cp, b, m, k)-(s-theta)*load/r)
    assert size == bound and min(gaps) > 0
    print(f"  k={k}, mix={d}, rho<={float(rho):.10f}, entropy margins",
          *(f"{float(g):.6f}" for g in gaps))


def check_tails():
    assert sum(F(1, factorial(i)) for i in range(6))+F(7, 6*factorial(6)) < E
    tail_code(TAILS[0], 2, 2048, 6, 89, 242, F("0.203"), 6, 64, 38, F("1.05"))
    tail_code(TAILS[1], 3, 32768, 7, 136, 29, F("0.072"), 7, 256, 30,
              F("8.54"), (15, 128, 546, 1331))
    tail_code(TAILS[2], 2, 2800, 9, 128, None, None, 6, 160, 26, F("1.01"))


def folds(row, Q):
    """New prefix thresholds. All seeds enter H, 27 enter the affine batch."""
    k, n, Z, size, T, seeds = row
    assert 27 <= seeds <= 8*k < Q
    ratio = F(n-Z,T-Z)
    separation = F(comb(size, 2)*(8*k+1), Q)
    fees = [separation + DELTA[0]]
    schedules = ((4, 4, 1, 2**52, 2**60),
                 (3, 2, 1, 2**51, 2**60),
                 (3, 2, 3, 2**44, 3*2**61))
    V0 = F(0)
    for i, (a, degree, power, scale, endpoint) in enumerate(schedules):
        J = seeds+a
        S = [(scale*v**power)//128 for v in range(J)]+[endpoint//128]
        if k == 64:
            S = [5*v//4 for v in S]
        assert S[0] == 0 and all(x < y for x, y in zip(S, S[1:]))
        probability = F(0)
        for j in range(2, J+1):
            if j == J:
                count = (Q*size)**J
            else:
                count = sum(comb(j, d)*(Q*size)**d*(size*n*ratio**(d-2))**(j-d)
                            for d in range(2, j+1)
                            if S[j] <= (n+1)*d*ratio**max(0, j-d-1))
            r = max(0, j-a)
            hit = F(prod(8*k+h for h in range(1, r+1)), Q**r)
            probability += count*hit/prod(S[j]-S[v] for v in range(j))
        V0 += probability/prod(DELTA[:i+2])
        reserve = DELTA[i+2] if i < 2 else 0
        fees.append(F(S[-1]+2+degree*size, Q) + reserve)
    assert 0 < V0 < 1 and K*max(fees) < F("0.345211")
    print(f"  k={k}, seeds={seeds}, -log2(V0)="
          f"{log2(V0.denominator)-log2(V0.numerator):.6f}, "
          f"scaled local fee={float(K*max(fees)):.10f}")
    return max(fees)


def rates_for(Q, draws, T):
    thresholds = (T,) + tuple(r[4] for r in TAILS)
    assert len(draws) == 4 and min(draws[:3]) >= 28
    return [F(t-1, n)**s + (F(28, Q)+DELTA[1] if i < 3 else 0)
            for i, (t, n, s) in enumerate(zip(thresholds, LENGTHS, draws))]


def cost(Q, beta, profile):
    """Conditional work bound. All ideal setup and verification calls charged."""
    draws, expected = PROFILES[profile]
    rates = rates_for(Q, draws, 103300 if profile == "packed" else RS_T)
    gates = tuple(F("0.874")*H//(K*r) for r in rates)
    assert gates == expected and 2**44 <= min(gates) and max(gates) < H
    alpha = max(r*h/H for r, h in zip(rates, gates))
    assert K*alpha <= F("0.874")
    pset = (F(1, 2**165) if profile == "packed" else 0) + F(24, 2**160)
    a = F(K+1, 2*C)/(1-F(K-1, 2**1600))
    b = max(rates)*F(1+H*K, C)
    scaled = K*(pset + max(alpha, beta+a+b))
    assert scaled < F("0.875020")
    print(" ", profile, "scaled joint coefficient under stated assumptions:", float(scaled))
    trials = sum(F(H, h) for h in gates)
    if profile == "packed":
        assert F("660002.3053") < trials < F("660002.3054")
    print("  gates:", *gates)
    print(f"  ideal uncapped serial trials: {float(trials):.6f}")


def communication(profile):
    # Four roots and nonces. One anchor value, 3 x 16 initial row claims,
    # 24 switch coefficients, 64 disclosed scalars and 12 terminal replies.
    draws, _ = PROFILES[profile]
    fixed = FIXED_BYTES
    lengths = LENGTHS
    full = (16*8, 8*24, 8*24, 8*24)
    # The last tree authenticates full leaves, transmitting seven differences.
    sent = full[:3]+(7*24,)
    assert sent == WIDTHS
    terms = [merkle_bytes(n, s, w) for n, s, w in zip(lengths, draws, sent)]
    volume = sum(n*w for n, w in zip(lengths, full))
    total = (fixed+sum(terms))/1024
    assert volume == 85*2**19
    if profile == "packed":
        assert F("86.824421") < total < F("86.824422")
    print(" ", profile, "raw inputs:", 32*32768, "draws:", *draws)
    print("  fixed bytes:", fixed, "tree KiB:", *(f"{float(x/1024):.6f}" for x in terms))
    print(f"  expected commitment + proof: {float(total):.9f} KiB")
    worst = fixed+sum(worst_tree_bytes(n, s, w) for n, s, w in zip(lengths, draws, sent))
    assert worst <= 96*1024
    print(f"  worst wire: {worst} B = {worst/1024:.9f} KiB")
    print(f"  full leaf payload: {volume/2**20:.1f} MiB")


def frontier():
    """Exact mean-size vs ideal trials among 31-bit RS schedules up to 90 KiB.

    Use the smaller prime for common gates. The three gated rates decrease
    with p, and the fourth is independent of p. Each row of the search obeys
    the same conditional work proof. The gate floor is part of this search.
    """
    Q = FIELDS["BabyBear"]**6
    choices = []
    for i, (n, T, width) in enumerate(zip(LENGTHS, (RS_T, 8192, 1024, 160), WIDTHS)):
        values = []
        start = 28 if i < 3 else 1
        for s in range(start, 150):
            rate = F(T-1, n)**s + (F(28, Q)+DELTA[1] if i < 3 else 0)
            gate = F("0.874")*H//(K*rate)
            if gate >= H:
                break
            if gate >= 2**44:
                values.append((s, merkle_bytes(n, s, width), F(H, gate)))
        assert values and (s < 149 or i < 3)
        choices.append(values)
    # The least other coordinates bound the number of draws worth visiting.
    budget = 90*1024-FIXED_BYTES
    minimum = sum(c[0][1] for c in choices)
    for i, c in enumerate(choices):
        limit = budget-minimum+c[0][1]
        if i < 3:
            assert c[-1][1] > limit
        choices[i] = [row for row in c if row[1] <= limit]
    labels = {v[0]:name for name, v in PROFILES.items() if name != "packed"}
    pts = []
    for rows in product(*choices):
        ss, wires, costs = zip(*rows)
        wire = sum(wires)
        if wire <= budget:
            pts.append((wire+FIXED_BYTES, sum(costs), ss))
    best = None
    selected = set()
    print("draws,mean_KiB,ideal_trials,profile")
    for wire, work, ss in sorted(pts):
        if best is None or work < best:
            best = work
            selected.add(ss)
            print("/".join(map(str, ss)), f"{float(wire/1024):.9f}",
                  f"{float(work):.6f}", labels.get(ss, ""), sep=",")
    assert set(labels).issubset(selected)


def main():
    if not __debug__:
        raise RuntimeError("Assertions required. Disable -O and PYTHONOPTIMIZE.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=list(PROFILES))
    parser.add_argument("--frontier", action="store_true")
    args = parser.parse_args()
    names = [args.profile] if args.profile else list(PROFILES)
    print("Finite inequalities and ideal costs only")
    for p in FIELDS.values():
        assert all(p % i for i in range(2, isqrt(p)+1))
        assert p**10 > 2**309 and p**2 < Q_UP
    check_tails()
    for name, p in FIELDS.items():
        valid = [key for key in names if key == "packed" or name != "M31"]
        if not valid:
            continue
        print(name, p)
        q, Q = p**2, p**6
        tail_beta = max(F(2, Q), *(folds(row, Q) for row in TAILS))
        if any(key != "packed" for key in valid):
            rs_beta = rs_head(p, q, Q)
        for key in valid:
            beta = packed_head(q, Q) if key == "packed" else rs_beta
            cost(Q, max(beta, tail_beta), key)
    for key in names:
        communication(key)
    if args.frontier:
        frontier()
    print("PASS: conditional parameter checks only. See the appendix on composition for assumptions.")


if __name__ == "__main__":
    main()
