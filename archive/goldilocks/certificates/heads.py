"""Finite checks for the two first-table encoders in the manuscript."""

from fractions import Fraction as F
from math import ceil, comb

Q_BASE = 2**64 - 2**32 + 1
N, T, L = 262144, 99514, 220000


def paired():
    """Five-variable evaluations followed by ten paired layers."""
    q, n = Q_BASE, N // 2
    unit = F(1, 2**147)

    def u(j):
        return 2**j + 3

    def single(h):
        return q**32 * (F(33, 32*q)**h + F(1024, q**4)*F(5, q)**h)

    # Simultaneous good event at the base and first layer (seven costs).
    base = comb(256, 36)*single(36)/(q-1)
    proper = sum(comb(5, j)*comb(256, u(j)+1)*q**(2**j)*F(j, q)**(u(j)+1)/(q-1)
                 for j in range(1, 5))
    dep = F(comb(256, 2), q**5)
    for t in range(3, 26):
        bias = 1 + q**32*F(20, q*(q-1))**t + 30*q**18*F(5, q-1)**t
        dep += comb(256, t)*(q-1)**(t-1)*bias/q**32
    loss = sum(comb(256, h)*comb(h, 3)*F(20, q*q)**3 for h in range(28, 34))

    def mass(h, r):
        # Nonzero tuples annihilating h fixed rows, grouped by rank.
        z = sum(comb(h, e)*F(20, q*q)**e*q**(r*(32-h+e))
                for e in range(3) if h-e <= 30 and (e == 0 or h-e >= 25))
        if h >= 31:
            z += single(h)*F(q**r-1, q-1)
        return z

    b, M, R = 355*2**49, 2**60, 2**59
    assert 1 <= R < M <= b*b
    A = (1 + F(2*M, q) + F(20*M*M, q*q))**256 * (
        q**64 + sum(comb(5, j)*q**(2**j + 2**(6-j))*M**(2*u(j))
                    for j in range(1, 5)))
    general = A/((q-1)*M**72)
    ray = F(q+1, q-1)*sum(comb(256, h)*single(h)*comb(256-h, 72-2*h)*F(2, q)**(72-2*h)
                           for h in range(36))
    slope = q*comb(256, 5)*F(2, q)**5
    assert max(base, proper, dep, loss, general, ray, slope) < unit

    # The two inputs to level two share their first-layer slopes.
    I = (1 + F(20*b*b, q*q))**256 * sum(
        comb(256, h)*b**(4*h)*mass(h, 4) for h in range(36))
    rays = (q+1)*sum(comb(256, h)*single(h)*b**(4*h)*sum(
        comb(256-h, j)*F(2*b*b, q)**j for j in range(min(4, 71-2*h)+1))
        for h in range(36))
    II = (q+1)*(F(b*b, M)**71*A + rays)
    III = (q+1)*b**8*sum(comb(256, h)*b**(4*h)*mass(h, 2) for h in range(33))
    IV = 30*q**36*F(b*b, R)**71*(1+F(2*R, q))**256*sum(
        comb(256, h)*F(5*R*R, q)**h for h in range(25))
    S = I + II + III + IV
    assert S < F(3, 2)*2**8193

    def moment(i, exponent):
        # Round upward before taking powers, keeping ~45 significant bits.
        bound = S*F(q+1, q-1)*(1+F(2*(b-1), q))**(512*(i-1))/unit
        step = 2**(exponent-45)
        return ceil(bound/step)*step

    G9, G10 = moment(9, 8467), moment(10, 8479)
    Z = 37785
    assert G10**256 < (q-1)*b**(Z+1)
    assert Z < T and T*T < N*Z and comb(L, 2) < q

    # Third moment of collisions at the last layer. The factor two
    # upper-bounds the cost of the change of basis.
    log_b = F("57.4716")
    assert b**log_b.denominator > 1 << log_b.numerator
    U, H, a = F("0.591233"), F("14.5"), F("0.379656")
    D = 4*log_b/56
    factor = ceil((1 + F(6*(2**56-1), q))*2**32)
    assert factor == 4395630593 and 1/(1-F(6, q+1)) < 2
    assert G9**512 * factor**n < (q-1) << (56*n*U//1 - 147 - 1 + 32*n)

    # Positive quadratic minorant of g on [0, 1/2].
    B, e = 6-D, F("0.284")
    a0, a1, a2 = 2*a*B*H-6*H*a*a, -H*B-B*B-6*H*a, 8*H+12*B
    g0 = a0 + a1*e + a2*e**2 - 57*e**3
    g1 = a1 + 2*a2*e - 171*e**2
    g2 = a2 - 114*e - F(57, 2)
    assert H > D > 3 and g2 > 0 and g1*g1 < 4*g0*g2
    t, rho = F(T, N), F(Z, N)
    lower = (D-H)*(rho+(t-rho)/L) + H*(2*a*t-a*a)
    pair = D/3 + (D*F(2, 3)+2)*rho
    upper = ((L-1)*(L-2)*U + 3*(L-1)*pair + D)/L**2
    assert lower-upper > F("0.00000248")
    print(f"p79: Z <= {Z}, list < {L}, score gap {float(lower-upper):.10g}")
    return 10*unit


def factorial_logs(size):
    """Lower bounds on 1024 log2(j!) with error strictly below 4 units."""
    # Each normalization loses a factor <= 1 + 2^-96. The leading-bit
    # lookup loses <= 1 + 2^-10. Use log2(1+x) <= 2x, then floor once.
    assert 1 + 2048*(F(1, 1024)+F(size, 2**96)) < 4
    table = [(i**1024).bit_length()-1-10*1024 for i in range(1024, 2048)]
    f = [0]
    mantissa, exponent = 1 << 96, 0
    for i in range(1, size+1):
        mantissa *= i
        shift = mantissa.bit_length()-97
        mantissa >>= shift
        exponent += shift
        f.append(exponent*1024 + table[(mantissa >> 86)-1024])
    return f


def low512():
    """Double accumulator base. Exhaust all support/reset types by subdivision."""
    k, d, w, M = 512, 6, 58, 33475
    n, scale, q = 8*k, 1024, Q_BASE
    assert n < 2**w < q-1 and (q-1)**scale >= 1 << (64*scale-1)
    f = factorial_logs(n*d)

    def hi(m, r):
        assert 0 <= r <= m
        return f[m]-f[r]-f[m-r]+4

    def lo(m, r):
        return hi(m, r)-12

    def interval(m, a, b):
        # Unimodality in the lower argument.
        return hi(m, max(a, min(b, m//2)))

    stack = [(1, k, 0, n, 0, n, 0, n//2)]
    boxes = 0
    while stack:
        boxes += 1
        # Four inclusive intervals, one for each of t, x, b, c.
        t, t_hi, x, X, b, B, c, D = stack.pop()
        X = min(X, n-8*t, n-b-2*c)
        B = min(B, n-x-2*c, 8*d*t_hi)
        D = min(D, (n-x-b)//2)
        t_hi = min(t_hi, (n-x)//8)
        if x > X or b > B or c > D or t > t_hi:
            continue
        ell, h = max(0, n-X-B, 2*c), n-x-b
        if ell > h:
            continue
        score = (interval(k, t, t_hi) + interval(n-x, b, B)
                 + interval(min(n, X+B), b, B) + interval(h-c, c, D)
                 + hi(d*(n-x), 8*d*t) - lo(d*n, 8*d*t))
        # Optimize the clipped moment over final zero counts.
        r = t_hi-b-c
        g = r*(64*scale-int(r < 0))-M*scale
        ceiling = min(0, (r-1)*(64*scale-1))
        z = min(n-ell+D, X+b+c, max(0, (ceiling-g)//(w*scale)))
        score += min(ceiling, g+w*(X+b+c)*scale)
        # Hypergeometric lower tail. If masses increase through D, use
        # (D+1) times the last mass. Otherwise use probability one.
        if D < min(z, ell) and (z-D+1)*(ell-D+1) >= D*(n-z-ell+D):
            score += min(0, hi(z, D)+hi(n-z, ell-D)-lo(n, ell)
                         + (D+1).bit_length()*scale)
        if score <= -225*scale:
            continue
        bounds = [t, t_hi, x, X, b, B, c, D]
        widths = [8*(t_hi-t), X-x, B-b, D-c]
        assert max(widths) > 0, ("uncertified type", bounds, score)
        j = 2*widths.index(max(widths))
        mid = (bounds[j]+bounds[j+1])//2
        right = bounds.copy()
        right[j], bounds[j+1] = mid+1, mid
        stack.extend((right, bounds))

    # Count integer types including the fifth coordinate z, not boxes.
    assert boxes == 455471
    assert k*(n+1)**3*(n//2+1) <= 2**(225-168)
    layers = 6
    assert n << layers == N and F(q+1, q-1) < 2
    factor = 2**35 + 2**30 + 1
    assert 1 + F(2*(2**w-1), q) <= F(factor, 2**35)
    power = n*layers//2
    bump = (factor**power-1).bit_length()-35*power
    bound = (M+147+1+bump)*2**layers
    cap = (bound-63)//w
    assert bound == 2186816 and q-1 > 2**63 and cap == 37702
    assert cap < T and T*T > N*cap
    size = N*(T-cap)//(T*T-N*cap)
    assert size == 823 < L
    print(f"low512: {boxes} boxes, moment <= 2^{bound}, Z <= {cap}, list <= {size}")
    return F(1, 2**168) + F(1, 2**147)
