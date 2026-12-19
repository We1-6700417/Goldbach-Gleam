"""Brun--Titchmarsh re-estimation of the upper table, with a cutoff audit.

The failure result is about the explicit estimate, not a theorem on the
actual size of a prime or semiprime set. See prime-sieve-limits.md.
"""
from fractions import Fraction as Q
from math import prod
from prime_plus_three import (K, MAX_J, SCALE, MIN_MAIN, H, input_bounds, exp_upper,
                              primes, cell)
from four_factors import ceildiv
from mixed_model import check
import prime_plus_three as base

CUTOFF = 24
GRID = CUTOFF*K
LIMIT = 5000


def caps():
    # Each active prime can enter the extra congruence restriction.
    D = 1
    result = []
    for p in [2]+primes(29):
        if p > 2:
            D *= p
        v = ((14*H//100)**K//(D**K)).bit_length()-1
        # log(2)>0.693. Numerator 84 uses log(H)<42.
        result.append((p, v, [ceildiv(84000*K*SCALE, 693*(v-j))
                              for j in range(min(MAX_J+1, v))]))
    return result


def stages():
    # Read the unsieved rounded arrays.
    l, u = base.defects(2)
    choices = caps()
    active = []
    for p in [2]+primes(LIMIT):
        if p != 2:
            k = cell(p)
            l, u = (
                [min(SCALE, ceildiv((p-1)*v+u[j+k], p-2))
                 if j+k <= MAX_J else SCALE for j, v in enumerate(l)],
                [ceildiv((p-1)*v+l[min(j+k, MAX_J)], p-2)
                 for j, v in enumerate(u)])
            for i, costs in enumerate(active):
                active[i] = [ceildiv(v*(p-1), p-2) for v in costs]
        new = [costs for q, _, costs in choices if p == q]
        active.extend(new)
        for costs in active:
            for j, value in enumerate(costs):
                u[j] = min(u[j], value-SCALE)
        check(min(u) >= 0)
        yield p, l[0], u
        if l[0] == SCALE:
            break


def three_bound(z, lower, u, ps):
    # Use Y=2^23. Fractional logarithms are rounded down on dyadic cells
    # of width 1/256, independently of the grid for the moduli.
    b = 23
    vmin = prod(Q(p-2, p-1) for p in primes(z))
    sq = debit = 0
    for p in ps:
        if p <= z:
            continue
        if p > 2**b:
            break
        if p <= 2**16:
            sq += ceildiv(SCALE+u[cell(p*p)], p*(p-1))
        lg = (p**256).bit_length()-1
        debit += ceildiv((SCALE+u[cell(p)])*(256*b-lg), (p-1)*256*b)
    tau = 4-Q(493, 8*b)
    tail = 42*(Q(H//4, 2**16)+2*10**9)/(MIN_MAIN*vmin)
    loss = Q(sq, SCALE)+tail
    charge = Q(debit, SCALE)/tau
    rho = 1-Q(lower, SCALE)-loss-charge
    count = rho*MIN_MAIN*vmin/42
    print('z, lower defect, square loss, charge, residue, mass/H (floor x 1e9), count floor',
          z, *(v*10**9//1 for v in [Q(lower, SCALE), loss, charge, rho,
                                     count*42*42/H]), count//1)
    check(count > {17: 123796123563653, 29: 109178815847379, 103: 10688957854259}[z])
    check(count*42*42/H > Q({17: 218376, 29: 192591, 103: 18855}[z], 10**6))


def main():
    input_bounds()
    check(exp_upper(Q(693, 1000)) < 2)
    ps = primes(2**CUTOFF)
    bins = [0]*(GRID+1)
    for p in ps:
        bins[cell(p)] += SCALE//(p-1)
    worst = Q(0)
    last = 0
    for z, lower, u in stages():
        if lower == SCALE:
            last = z
            break
        if z != 2:
            bins[cell(z)] -= SCALE//(z-1)
        if z in (17, 29, 103):
            three_bound(z, lower, u, ps)
        a = c = 0
        # Use smaller positive coefficients than the sieve actually
        # charges. Subtracting a negative term can only weaken this test.
        for j in range(cell(z), GRID+1):
            add = bins[j]*(SCALE+u[j])
            a += add
            c += add*j
            if a >= 3*(SCALE-lower)*SCALE:
                break
        check(a >= 3*(SCALE-lower)*SCALE)
        check(24*c < K*493*a)
        if Q(c, K*a) > worst:
            worst, params = Q(c, K*a), (z, j)
    check(last == 4373 and worst < Q(14457, 1000))
    print('first saturated cutoff, worst mean log2 upper bound (ceil x 1e6), z and cell:',
          last, ceildiv(worst.numerator*10**6, worst.denominator), params)


if __name__ == '__main__':
    main()
