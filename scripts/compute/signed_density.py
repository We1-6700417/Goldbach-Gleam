"""Finite bounds for the proportion satisfying the actual signed inequality.

Every comparison uses rational arithmetic. Analytic steps are in signed-density.md.
"""
from fractions import Fraction as Q
from math import prod
from mixed_model import H, L, C, B, SMALL, LARGE, weight, major_upper, check
from major105 import PRIMES, E, W, terms_for, envelope
from prime_plus_four import defects, SCALE

UPPER = Q(558, 100)


def weighted_moment(ps, k, count):
    # Positive divisor expansion. Each term has discrepancy <= 1/count.
    acc = Q(1)
    worst = Q(1)
    for p in ps:
        low, high = (1+weight(p, False))**k, (1+weight(p, True))**k
        acc *= low+(high-low)/p
        worst *= high
    return acc+worst/count


def ap_errors(d, count):
    # Return lower bound on mean R/H relative to the fixed factors,
    # and the cost of the changing-denominator terms in the mean M/H.
    X = d*count
    if d == 2:
        # Buethe: theta(H) - theta(H/2) and theta(q_end) - theta(q_start-1)
        check(Q(365, 100)**2 > Q(195, 100)**2 * Q(7, 2))
        ax, aq = 1-Q(39, 10**10), 1-Q(d-1+365*10**7, X)
    else:
        check(d == 210)
        # Mod 210: use r=105 with f=48 on odd primes only.
        r, f = 105, 48
        check(f == d * prod(Q(p-1, p) for p in PRIMES if d % p == 0))
        ax = 1-Q(4*(96*r+20*f), 2*10**8)
        aq = 1-Q(d-1, X)-Q((336*r+43*f)*H, 10**8*X)
    # Bound |K| < 1 and |K'| <= 4 (B/q)^2.
    arc_tail = Q(B**2, count)+Q(8*B**3*d, H)
    return ax*aq, arc_tail


def verify(d, count, k, target):
    free = PRIMES[1:] if d == 2 else LARGE
    moment = weighted_moment(free, k, count)
    gain, arc_tail = ap_errors(d, count)
    print('d, block size, target, k, normalized mass gain (floor 1e-9):',
          d, count, target, k, gain*10**9//1)
    for mask in range(1 if d == 2 else 8):
        s = tuple(p for j, p in enumerate(SMALL) if mask & (1 << j))
        fixed = Q(1) if d == 2 else prod(1+weight(p, p in s) for p in SMALL)
        terms = {1: Q(1), 2: Q(1)} if d == 2 else terms_for(s)
        maj = major_upper(terms, 1, Q(1), True)+E+arc_tail
        surplus = fixed*gain-maj+Q(1, 4)
        check(surplus > 0)
        rhs = (UPPER*fixed)**k * moment * target**(k-1)
        check(surplus**k > rhs)
        print('  ', s, 'surplus floor 1e-6:', surplus*10**6//1,
              'ratio of kth powers floor 1e-3:', surplus**k*1000//rhs)


def main():
    _, u = defects()
    check(43*(1+Q(u[0], SCALE))/W < Q(567, 100))
    check(Q(567, 100) - Q(2, 5)/(W/2) <= UPPER)
    for mask in range(8):
        s = tuple(p for j, p in enumerate(SMALL) if mask & (1 << j))
        check(-envelope(s, -1) > Q(65, 100))
    verify(2, 10_000_000_000, 16, Q(4, 1000))
    verify(2, 50_000_000_000, 16, Q(16, 1000))
    total = (C-L)//2+1
    verify(2, total, 16, Q(1, 50))
    print('full interval minimum successes', total//50+1)
    verify(210, 48_000_000_000_000, 30, Q(1, 100))


if __name__ == '__main__':
    main()
