"""Finite checks for the Goldilocks head in the manuscript."""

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


