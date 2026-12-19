"""Exact window, true prime major arcs, three-factor relaxation of the total mass."""
from fractions import Fraction as Q
from math import prod
from mixed_model import H, L, C, SMALL, LARGE, major_upper, weight, check, check_cos_tail
from major105 import terms_for, E
from prime_plus_three import (K, SCALE, ceildiv, primes, cell, exp_lower, exp_upper)

Z = 17
B = Q(371, 1000)
OUTSIDE = Q(115, 10**6)
RATE = Q(133, 10**9)
PSET = tuple(primes(Z))
W = 2*prod(Q(p, p-1) for p in PSET)
MAX_J = 36*K
LOG_Y = 24
TAU = 4-Q(493, 8*LOG_Y)


def inputs():
    X = Q(707, 1000)
    a, h, m, height = Q(26, 100), Q(12, 1000), 18, 250
    check(2*X*(a+a**3/6) > B)
    check(X*exp_upper(a+m*h) < Q(115, 100))
    check(X > Q(43, 100)*exp_upper(a+m*h))
    check(2*a*X > Q(29, 100)*exp_upper(m*h))
    check(X*exp_upper(Q(346, 1000)) < 1 and 2*X > exp_upper(Q(346, 1000)))
    # Average over the logarithmic shift. The boundary loss is absolute,
    # paid once, after all congruence and signed-weight estimates.
    tail = 2*Q(115, 100)*exp_upper(m*h*h*105**2/6)/(105*exp_lower(1+105*Q(86, 1000)))
    check(tail+Q(5*10**9, H) < OUTSIDE)
    c = Q(208, 100)
    check(2*exp_upper((a*a+m*h*h)/2) < c)
    check(exp_lower(15)*16 > 400000/h)
    check(exp_lower(Q(308, 100)) > a/h)
    check(c*(5*Q(308, 100)+6*Q(m+1, m)+13*a) < 53)
    high = c*(Q(17, 3*m)+Q(1, 3*m*m)+(26+Q(1, m+1))/height)/(h*height)**m
    check(high < Q(23, 10**10))
    check((841*10**6)**2 > X*H)
    check((53*841*10**6+high*X*H+2200000000+10**5)/(B*H) < RATE)
    check(exp_upper(Q(693, 1000)) < 2)
    check(exp_lower(42) > Q(115, 100)*H)
    check(exp_upper(21)**2 < 13*2**58-H)
    check((7*H//2)**8 < 2**493)
    check(4*H <= (2*10**9)**2)


def bt_cap(r):
    # Cap on 1+u when the product of the active sieving primes is r.
    v = ((29*H//100)**K//(r**K)).bit_length()-1
    return [ceildiv(84000*K*SCALE, 693*(v-j)) for j in range(min(MAX_J+1, v))]


def base_arrays():
    l, u = [], []
    for j, b in enumerate(bt_cap(1)):
        if 1 << j <= 400000**K:
            lo, hi = 0, 400000
            while hi-lo > 1:
                t = (lo+hi)//2
                if t**K < 1 << j:
                    lo = t
                else:
                    hi = t
            check((hi-1)**K < 1 << j <= hi**K)
            e = ceildiv(RATE.numerator*hi*SCALE, RATE.denominator)
            l.append(e)
            u.append(min(e, b-SCALE))
        else:
            l.append(SCALE)
            u.append(b-SCALE)
    check(len(u) == MAX_J+1 and min(u) >= 0)
    return l, u


def defects(selected, initial):
    l, u = initial
    caps = [bt_cap(1)]
    r = 1
    for p in PSET:
        if p in selected:
            continue
        r *= p
        k = cell(p)
        l, u = (
            [min(SCALE, ceildiv((p-1)*v+u[j+k], p-2))
             if j+k <= MAX_J else SCALE for j, v in enumerate(l)],
            [ceildiv((p-1)*v+l[min(j+k, MAX_J)], p-2)
             for j, v in enumerate(u)])
        caps = [[ceildiv(v*(p-1), p-2) for v in row] for row in caps]
        caps.append(bt_cap(r))
        for row in caps:
            for j, b in enumerate(row):
                u[j] = min(u[j], b-SCALE)
    check(min(u) >= 0)
    return l[0], u


def bins():
    sq = [0]*(MAX_J+1)
    fee = sq.copy()
    actual = 0
    square_debit = 0
    for p in primes(2**LOG_Y):
        if p <= Z:
            continue
        if p <= 2**18:
            sq[cell(p*p)] += ceildiv(SCALE, p*(p-1))
            square_debit += ceildiv(SCALE, p*p)
        lg = (p**256).bit_length()-1
        fee[cell(p)] += ceildiv(SCALE*(256*LOG_Y-lg), (p-1)*256*LOG_Y)
        actual += ceildiv(SCALE*(256*LOG_Y-lg), p*256*LOG_Y)
    audit_composites(actual, square_debit)
    return sq, fee


def audit_composites(actual, sq):
    # Here n, rather than the prime first summand, is the variable.
    m = (C-L)//2+1
    v = 2/W
    count_err = 2**len(PSET)
    rough = v-Q(count_err, m)
    charges = (v*Q(actual, SCALE)+Q(count_err*2**LOG_Y, m))/TAU
    squares = v*Q(sq, SCALE)+Q(count_err*2**18, m)+Q(1, 2**18)+Q(2*10**9, m)
    primes_upper = Q(C-L+1+4*10**9, 42*m)
    theta_lower = B*(1-RATE)-OUTSIDE
    avg = 42*theta_lower*(rough-charges-squares-primes_upper)
    print('mean normalized signed composite contribution (floor x 1e6)', avg*10**6//1)
    check(avg > 1)


def row(selected, initial, sq, fee):
    l, u = defects(selected, initial)
    def debit(table):
        return Q(sum(v*(SCALE+e) for v, e in zip(table, u)), SCALE**2)
    f = prod(1+weight(p, p in selected) for p in PSET)
    v = prod(Q(p-2, p-1) for p in PSET if p not in selected)
    check(v == 2*f/W)
    big_sq = 42*(Q(2, 5*2**18)+Q(2*10**9, H))
    residue = 1-Q(l, SCALE)-debit(sq)-debit(fee)/TAU
    lower = B*v*residue-big_sq-OUTSIDE
    check(lower > 0)
    terms = terms_for(selected)
    def model(p, inside):
        return major_upper(terms, p, weight(p, inside), True)
    upper = major_upper(terms, 1, Q(1), True)+E
    for p in LARGE:
        if p <= Z:
            upper += model(p, p in selected)
        else:
            # If p|n then the charge for p is exactly zero.
            save = (1-Q(7, LOG_Y))/(p-1)/TAU
            upper += max(model(p, False), model(p, True)-42*B*v*save)
    margin = 42*lower-upper+Q(1, 4)
    return lower*H/42, 42*lower, margin, residue


def main():
    inputs()
    check_cos_tail()
    start = base_arrays()
    sq, fee = bins()
    rows = {}
    for m in range(1 << len(PSET)):
        s = tuple(p for j, p in enumerate(PSET) if m & (1 << j))
        rows[s] = row(s, start, sq, fee)
        count, mass, margin, residue = rows[s]
        check(count > 297_150_726_367_904)
        check(mass > Q(524173, 10**6))
        check(margin > Q(10695, 10**5))
        check(residue > Q(141178, 10**6))
    for j, title in enumerate(['count', 'mass/H', 'margin/H', 'residue']):
        v, s = min((values[j], s) for s, values in rows.items())
        print('minimum', title, 'at', s, 'floor times 1e9', v*10**9//1)
    for m in range(8):
        s = tuple(p for j, p in enumerate(SMALL) if m & (1 << j))
        print('small class', s, 'minimum margin (floor times 1e6)',
              min(v[2] for t, v in rows.items() if tuple(p for p in t if p in SMALL) == s)*10**6//1)


if __name__ == '__main__':
    main()
