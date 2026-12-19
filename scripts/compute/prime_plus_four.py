"""Rational calculation for the prime + at most four factors window bound."""
from fractions import Fraction as Q
from math import comb, prod
from four_factors import (K, SCALE, cell, ceildiv, primes, upper_root)
from mixed_model import H, SMALL, certificate, check
from major105 import E

LIMIT = 400_000
RATE = Q(22, 10**7)
Z = 103
MAX_J = 30*K


def inputs():
    # BMOR Prop. 2.1 with Platt's finite range for all conductors <= 400000.
    T, m, c = 250, 17, Q(13, 2)
    check(1 <= T and m*c/T < Q(1, 2))
    low = (15 + 6 + Q(17**2, 6) + 13)*(1+m*c/(2*T))
    check(low < 105)
    high = (Q(17, 3*m)+Q(1, 3*m**2)+(26+Q(1, m+1))/T)
    high *= sum(comb(m, i)*(1+i*c/T)**(m+1) for i in range(m+1))/c**m
    check(high < Q(43, 10**9))
    check(3*m*c/(2*10**8)+3*Q(43, 10**9)+Q(2*110*171, 10**11) < RATE)
    # Crude estimate for any reduced class modulo d <= 2^30.
    ps = [2]+primes(47)
    check(42*(prod(Q(p-1, p) for p in ps) + Q(2**(len(ps)+30), H//2)) < 6)
    check(7*H//2 < min(2**62, (2*10**9)**2))


def defects():
    u, l = [], []
    for j in range(MAX_J+1):
        if 1 << j <= LIMIT**K:
            v = ceildiv(RATE.numerator*upper_root(SCALE**K << j), RATE.denominator)
            u.append(v)
            l.append(min(SCALE, v))
        else:
            u.append(5*SCALE)
            l.append(SCALE)
    for p in primes(Z):
        k = cell(p)
        check(l[-1] == SCALE)
        l, u = (
            [min(SCALE, ceildiv((p-1)*v+u[j+k], p-2))
             if j+k <= MAX_J else SCALE for j, v in enumerate(l)],
            [ceildiv((p-1)*v+l[min(j+k, MAX_J)], p-2)
             for j, v in enumerate(u)])
    return l, u


def main():
    inputs()
    l, u = defects()
    small = primes(Z)
    w = 2*prod(Q(p, p-1) for p in small)
    fmin = prod(1-Q(1, (p-1)**2) for p in small)
    vmin = 2*fmin/w
    sq = 0
    ps = [p for p in primes(2**22) if p > Z]
    for p in ps:
        if p > 2**15:
            break
        sq += ceildiv(SCALE+u[cell(p*p)], p*(p-1))
    square = Q(sq, SCALE)+42*(Q(1, 2*2**15)+Q(2*10**9, H//2))/vmin
    print('lower, upper defect, squares (ceil times 1e9):',
          *(ceildiv(v.numerator*10**9, v.denominator)
            for v in (Q(l[0], SCALE), Q(u[0], SCALE), square)))
    for factors, b in ((4, 17), (3, 19), (2, 22)):
        tau = factors+1-Q(62, b)
        check(tau > 0 and b <= 22)
        acc = 0
        for p in ps:
            if p > 2**b:
                break
            lg = (p**256).bit_length()-1
            acc += ceildiv((SCALE+u[cell(p)])*(256*b-lg), (p-1)*256*b)
        cost = Q(acc, SCALE)
        rho = 1-Q(l[0], SCALE)-square-cost/tau
        c = 42*rho/w
        print('factors, log2(Y), cost, rho, c (last three floor times 1e9):',
              factors, b, *(a*10**9//1 for a in (cost, rho, c)))
        if factors != 4:
            check(rho < 0)
            continue
        check(c > Q(17186, 10000))
        check(H*fmin*rho/w/42 > 644_252_473_989_809)
        print('strict universal count floor', H*fmin*rho/w//42)
        for mask in range(8):
            s = tuple(p for j, p in enumerate(SMALL) if 1 << j & mask)
            lower, _ = certificate(s, True, c*Q(500, 499))
            print(s, 'signed lower, floor times 1e6:', (lower-E)*10**6//1)
            check(lower-E > Q(4692, 10000))


if __name__ == "__main__":
    main()
