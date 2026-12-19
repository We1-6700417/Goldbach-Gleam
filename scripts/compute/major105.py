"""Exact rational verification for docs/findings/major105.md.

No sampling, complex quadrature or prime-list file.  The analytic inputs
of the proof (including the published finite-height zero checks) are NOT
verified by this program.  Run in the same directory as mixed_model.py.
"""
from fractions import Fraction as Q
from math import gcd, prod

from mixed_model import (B, C, H, L, SMALL, LARGE, certificate, check,
                         check_cos_tail, major_upper, weight)

PRIMES = (2,) + SMALL + LARGE
W = prod(Q(p, p - 1) for p in PRIMES)
E = Q(3, 1000)
ROUND = 10**12
PAIR_LOW, PAIR_HIGH = Q(173708, 100), Q(176335, 100)
BP = (333, 360, 332, 365, 330, 362, 337, 371)


def ceil(x):
    return -((-x) // 1)


def zero_bounds():
    # The estimates here use T >= 900000, 1 <= conductor <= r.
    m = 16
    low = 9 + 6 + Q(17**2, 6) + 13
    check(low * (1 + Q(3*m, 900000)) < 80)
    high = (Q(17, 3*m) + Q(m+1, 3*m**2)
            + Q(26, 900000) + Q(1, (m+1)*900000))
    check(high * (1 + Q(6*m, 900000))**(m+1) < Q(2, 5))
    check(Q(2, 5) / 3**m < Q(1, 10**8))
    # Kernel endpoint and quadratic polynomial coefficients.
    check(1 - Q(314, 100)**2/18 + Q(22, 7)**4/600 < Q(5, 8))
    check(2 * Q(22, 7) * Q(1254, 1000) < 8)
    check(4 * Q(22, 7)**2 * Q(377, 1000) / 3 < 5)


def arc_cost(d):
    ps = [p for p in PRIMES if d % p == 0]
    f = sum(gcd(r, d) == 1 for r in range(d))
    check(f == d * prod(Q(p-1, p) for p in ps))
    g = prod(2*p-3 for p in ps) if prod(ps) == d else 0
    r = d//2 if d % 4 == 2 else d
    h = Q(B, d)
    slope = Q(48*r + f, 10**8*f)
    i, j = slope + Q(90, 10**9), Q(7, 2)*slope + Q(180, 10**9)
    lin = Q(g, f)*(i*(4+(4*h+1)/12) + j*(4+Q(377, 3000)*(4*h+1)))
    quad = 2*h*d*f*i*j*(4+8*h+5*h*h)
    return lin, quad


def check_error():
    lin, quad = map(sum, zip(*(arc_cost(d) for d in range(1, B+1))))
    rounded = sum((v*ROUND)//1 + 1 for d in range(1, B+1) for v in arc_cost(d))
    check(lin+quad < Q(rounded, ROUND) < E)
    print("linear, quadratic (ceil in 1e-12):", ceil(lin*ROUND), ceil(quad*ROUND))
    print("sum with independent upward rounding (1e-12):", rounded)


def terms_for(selected):
    terms = {1: Q(1), 2: Q(1)}
    for p in SMALL:
        x = weight(p, p in selected)
        terms.update({q*p: a*x for q, a in terms.items() if q*p <= B})
    return terms


def envelope(selected, sign, n=None):
    """Upper bound on sign*M(n)/H, for a full class or a fixed n."""
    terms = terms_for(selected)
    def group(p, x):
        return major_upper(terms, p, sign*x, True)
    base = group(1, Q(1)) + E
    if n is not None:
        check(L <= n <= C and n % 2 == 0)
        check(selected == tuple(p for p in SMALL if n % p == 0))
        return base + sum(group(p, weight(p, n % p == 0)) for p in LARGE)
    limit, m = 0, 2*prod(selected)
    for p in LARGE:
        if p*m > C:
            break
        m *= p
        limit += 1
    gains = []
    for p in LARGE:
        absent = group(p, weight(p, False))
        base += absent
        gains.append(max(0, group(p, weight(p, True)) - absent))
    return base + sum(sorted(gains, reverse=True)[:limit])


def check_classes():
    check(len(PRIMES) == 27 and LARGE[0]*LARGE[1] > B)
    check(4*(C-L) > H and 1000*(C-L) < 254*H)
    # Start with x = 1 mod 2, then sieve the other 26 primes.
    wheel_err = Q(3**26, H)
    print("class | M lower,upper (1e-6) | necessary pairs > | bp | lambda*100 | slack (1e-6)")
    for mask, bp in enumerate(BP):
        s = tuple(p for j, p in enumerate(SMALL) if 1 << j & mask)
        lo, hi = -envelope(s, -1), envelope(s, 1)
        # Remove the 499/500 tail discount: the comparison is to the
        # finite wheel, not to the infinite singular product.
        beta = PAIR_LOW*Q(bp, 10000)
        value, lam = certificate(s, True, beta/W**2*Q(500, 499))
        slack = value + Q(1, 4) - E - beta*wheel_err
        check(slack > 0 and lo > Q(1, 4))
        print(s, lo*10**6//1, ceil(hi*10**6), (lo-Q(1, 4))*H//PAIR_HIGH,
              bp, lam, slack*10**6//1)
    print("n | M lower,upper (1e-6) | necessary pairs > | sufficient pairs >=")
    for n in (L, L+2, (L+C)//2, C-2, C, C//210*210):
        s = tuple(p for p in SMALL if n % p == 0)
        lo, hi = -envelope(s, -1, n), envelope(s, 1, n)
        print(n, lo*10**6//1, ceil(hi*10**6), (lo-Q(1, 4))*H//PAIR_HIGH,
              ceil((hi-Q(1, 4))*H/PAIR_LOW))
        if n == L+2:
            check(lo > Q(3, 2))


if __name__ == "__main__":
    zero_bounds()
    check_error()
    check_cos_tail()
    check_classes()
