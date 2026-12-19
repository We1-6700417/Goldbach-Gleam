"""Finite arithmetic in the smooth prime plus three-factor sieve.

Analytic inputs and their domains are spelled out in prime-plus-three.md.
The sieve tables use upward rounding. No floating point functions are used.
"""
from fractions import Fraction as Q
from math import factorial, isqrt, prod
from mixed_model import H, check
from four_factors import primes, ceildiv, SCALE

K = 64
Z = 29
Y2EXP = 41
MAX_J = 32*K
RATE = Q(22, 10**8)
X = 71*H//100
MIN_MAIN = 176*H//1000
T = 250
m = 18
a = Q(124, 1000)
h = Q(12, 1000)


def exp_lower(t):
    return sum(Q(t)**i / factorial(i) for i in range(50))


def exp_upper(t):
    check(0 <= t <= 25)
    return exp_lower(t)+Q(t)**50/factorial(50)/(1-Q(t)/51)


def input_bounds():
    check(a+m*h == Q(34, 100))
    check(X*exp_upper(a+m*h) < H and X > (H//2)*exp_upper(a+m*h))
    check(2*a*X > MIN_MAIN)
    check(2*a*X > 14*H//100*exp_upper(m*h))
    # Uniform constants for Brun-Titchmarsh in the two ranges.
    check(exp_lower(42) > H)
    check(exp_upper(Q(84*4, 15))*2**24 < 14*H//100)
    check(exp_upper(Q(84, 5))*2**32 < 14*H//100)
    # 2 cosh(a) cosh(h)^m <= 2 exp((a^2+m h^2)/2).
    c = Q(203, 100)
    check(2*exp_upper((a*a+m*h*h)/2) < c)
    check(exp_lower(15)*16 > 400000/h)
    check(exp_lower(Q(234, 100)) > a/h)
    # For the low part: N(t) <= 5t+13 until 1/h, then 6t+13.
    low = c*(5*Q(234, 100)+6*Q(m+1, m)+13*a)
    check(low < 40)
    high = c*(Q(17, 3*m)+Q(1, 3*m*m)+(26+Q(1, m+1))/T)/(h*T)**m
    check(high < Q(221, 10**11))
    check((843*10**6)**2 > X)
    check((40*843*10**6+high*X+2*10**9+10**5)/MIN_MAIN < RATE)
    check((7*H//2)**8 < 2**493 and 7*H//2 < (2*10**9)**2)
    check(exp_upper(21)**2 < 13*2**58-H)


def cell(d):
    return (d**K-1).bit_length()


def defects(z=Z):
    l, u = [], []
    for j in range(MAX_J+1):
        if 1 << j <= 400000**K:
            # Allow one whole modulus of excess at the top of a cell.
            lo, hi = 0, 400000
            while hi-lo > 1:
                t = (lo+hi)//2
                if t**K < 1 << j:
                    lo = t
                else:
                    hi = t
            check((hi-1)**K < 1 << j <= hi**K)
            v = ceildiv(RATE.numerator*hi*SCALE, RATE.denominator)
            u.append(v)
            l.append(v)
        else:
            u.append(11*SCALE//4 if j <= 24*K else 4*SCALE)
            l.append(SCALE)
    for p in primes(z):
        k = cell(p)
        l, u = (
            [min(SCALE, ceildiv((p-1)*v+u[j+k], p-2))
             if j+k <= MAX_J else SCALE for j, v in enumerate(l)],
            [ceildiv((p-1)*v+l[min(j+k, MAX_J)], p-2)
             for j, v in enumerate(u)])
    return l, u


def main():
    input_bounds()
    l, u = defects()
    vmin = prod(Q(p-2, p-1) for p in primes(Z))
    total = 0
    sq = 0
    for p in primes(isqrt(1 << Y2EXP)):
        if p <= Z:
            continue
        if p <= 2**16:
            sq += ceildiv(SCALE+u[cell(p*p)], p*(p-1))
        lg = (p**256).bit_length()-1
        total += ceildiv((SCALE+u[cell(p)])*(128*Y2EXP-lg), (p-1)*128*Y2EXP)
    # Large square divisors. Count only odd candidate first entries.
    tail = 42*(Q(H//4, 2**16)+2*10**9)/(MIN_MAIN*vmin)
    square = Q(sq, SCALE)+tail
    tau = 4-Q(493, 4*Y2EXP)
    charge = Q(total, SCALE)/tau
    rho = 1-Q(l[0], SCALE)-square-charge
    count = rho*MIN_MAIN*vmin/42
    for name, value in [('Vmin', vmin), ('lower defect', Q(l[0], SCALE)),
                        ('normalized charge', charge), ('squares',square),
                        ('residue',rho), ('count',count), ('mass/H',count*42*42/H)]:
        print(name, 'floor times 1e9:', value*10**9//1)
    check(rho > Q(26668, 10**6))
    check(count > 23_480_868_456_243)
    check(count*42*42/H > Q(4142, 10**5))


if __name__ == "__main__":
    main()
