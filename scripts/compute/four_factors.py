"""A finite interval sieve with at most four prime factors across both entries.

All error propagation and numeric bounds are integer or rational. The only
external prime estimate in the sieve is Buethe's bound for theta on a
specified finite interval. See docs/findings/four-factors.md.
"""
from fractions import Fraction as Q
from math import isqrt, prod
from mixed_model import H, check, certificate, SMALL
from major105 import E, PAIR_LOW

M = H // 4
K = 16
SCALE = 10**25
Z = 193
YEXP = 43
CUT = 19


def primes(z):
    flags = bytearray([1]) * (z+1)
    for p in range(2, isqrt(z)+1):
        if flags[p]:
            flags[p*p::p] = bytes((z-p*p)//p+1)
    return [p for p in range(3, z+1, 2) if flags[p]]


def ceildiv(a, b):
    return -((-a)//b)


def cell(p, k=K):
    return (p**k - 1).bit_length()


def upper_root(x):
    lo, hi = 0, 1 << ceildiv(x.bit_length(), K)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**K >= x:
            hi = mid
        else:
            lo = mid
    check((hi-1)**K < x <= hi**K)
    return hi


def relative_errors(sieved):
    """Uniform negative/positive deviations from the exact sieve density."""
    top = K*M.bit_length()
    u = [ceildiv(upper_root(SCALE**K << j), M) for j in range(top+1)]
    l = [min(SCALE, v) for v in u]
    for p in sieved:
        jump = cell(p)
        check(l[-1] == SCALE)
        l, u = (
            [min(SCALE, ceildiv(p*v + 2*u[j+jump], p-2))
             if j+jump <= top else SCALE for j, v in enumerate(l)],
            [ceildiv(p*v + 2*l[min(top, j+jump)], p-2)
             for j, v in enumerate(u)])
    return l, u


def cost(small, u, y):
    # Contributions for Z < p <= 2^CUT, and for squares in this same range.
    acc = sq = 0
    for p in small:
        f = (p**256).bit_length()-1  # <= 256 log_2 p
        acc += ceildiv((SCALE+u[cell(p)])*(256*y-f), p*256*y)
        sq += ceildiv(SCALE+u[cell(p*p)], p*p)
    # Partition the remaining primes at real powers 2^(j/K).
    # The upper bound for the integral costs 1/(j-1)-1/(K*y).
    tail = 0
    for j in range(CUT*K+1, y*K+1):
        sqrt_lo = 1 << ((j-1)//(2*K))
        # log(2) > 2/3, 1.95 / log(2) < 3.
        tail += ceildiv((SCALE+u[j])*(K*y-j+1)*(sqrt_lo+3*K),
                        (j-1)*K*y*sqrt_lo)
    return Q(acc, SCALE), Q(tail, SCALE), Q(sq, SCALE)


def main():
    ps = primes(2**CUT)
    sieved = [p for p in ps if p <= Z]
    small = [p for p in ps if p > Z]
    check(Z > 105 and 1423 <= 2**CUT < 2**YEXP <= 10**19)
    check(7*H**2//2 < 2**122 and 7*H//2 < (2*10**9)**2)
    l, u = relative_errors(sieved)
    w = 2*prod(Q(p, p-1) for p in sieved)
    fmin = prod(1-Q(1, (p-1)**2) for p in sieved)
    check(fmin > Q(33, 50))
    a, t, sq = cost(small, u, YEXP)
    square_tail = Q(2*M, 2**CUT) + 4*10**9
    # Lower bound for the sum of the signed weight after setting it to
    # zero on entries divisible by a square.
    tau = 5-Q(122, YEXP)
    residue = 1-Q(l[0], SCALE)-2*(a+t)/tau-2*sq-square_tail*w*w/(H*fmin)
    coefficient = PAIR_LOW*residue/(w*w)
    for name, v in [('W',w),('Fmin',fmin),('lower defect',Q(l[0], SCALE)),
                    ('small',a),('tail',t),('sq',sq),('residue',residue),
                    ('coefficient',coefficient),('universal count',H*fmin*residue/w**2)]:
        print(name, 'in [k,k+1) times 1e-9, k =', v*10**9//1)
    check(residue > Q(7472, 100000) and coefficient > Q(1429, 1000))
    check(H*fmin*residue/w**2 > 543_808_108_459_699)
    print('class | signed surplus above -1/4, floor times 1e6')
    for mask in range(8):
        s = tuple(p for j, p in enumerate(SMALL) if 1 << j & mask)
        lower, _ = certificate(s, True, coefficient)
        check(lower-E > Q(2676, 10000))
        print(s, (lower+Q(1,4)-E)*10**6//1)


if __name__ == "__main__":
    main()
