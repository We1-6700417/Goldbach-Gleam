"""Exact rational checks for docs/findings/mixed-model.md.

The result compares two deterministic models. No prime convolution is sampled.
Run without arguments using Python 3.9 or newer.
"""

from fractions import Fraction as Q
from math import comb, isqrt, prod


H = 10**18
L = 13 * 2**58
C = 4 * H
B = 105
SMALL = (3, 5, 7)
LARGE = tuple(p for p in range(11, B + 1)
              if all(p % k for k in range(2, isqrt(p) + 1)))


def check(condition):
    if not condition:
        raise ArithmeticError("model certificate failed")


def check_cos_tail():
    """P(s) bounds T(s)+3/8 from below for 0 <= s <= 8/3."""
    coeff = (Q(11, 8), -Q(11, 7), Q(1, 2), 0, -Q(1, 72), 0,
             Q(1, 3600), 0, -Q(1, 282240))
    for a, b in ((0, 2), (2, Q(8, 3))):
        # Coefficients of (1+t)^8 P((a+b*t)/(1+t)), divided by binom(8,k).
        vals = []
        for k in range(9):
            val = sum(c * comb(i, j) * a**(i - j) * b**j * comb(8 - i, k - j)
                      for i, c in enumerate(coeff)
                      for j in range(min(k, i) + 1) if k - j <= 8 - i)
            vals.append(val / comb(8, k))
        check(min(vals) > 0)
        print(f"P on [{a}, {b}]: min Bernstein coefficient = {min(vals)}")


def weight(p, divides):
    return Q(1, p - 1) if divides else -Q(1, (p - 1)**2)


def kernel_error(d, negative, refined):
    h = Q(B, d)
    if not refined:
        return 2 / (9 * h)
    m = 1 if negative else Q(3, 8)
    pi_lower = Q(157, 50)
    return (m + min(m, 4 / (pi_lower * h)) + 2 / (pi_lower * h)) / (
        2 * pi_lower**2 * h)


def major_upper(terms, p, x, refined):
    answer = Q(0)
    for q, y in terms.items():
        d = p * q
        if d <= B:
            c = x * y
            answer += c / 2 + abs(c) * kernel_error(d, c < 0, refined)
    return answer


def certificate(selected, refined, alpha=Q(1)):
    terms = {1: Q(1), 2: Q(1)}
    base = Q(499, 500) * alpha
    for p in SMALL:
        x = weight(p, p in selected)
        base *= 1 + x
        terms.update({q * p: y * x for q, y in terms.items() if q * p <= B})
    base *= prod(1 + weight(p, False) for p in LARGE)
    constant = major_upper(terms, 1, Q(1), refined)
    cases = [(Q(1, p - 2),
              major_upper(terms, p, weight(p, False), refined),
              major_upper(terms, p, weight(p, True), refined))
             for p in LARGE]

    def lower(lam):
        return (base * (1 - lam**2 / 2) - constant
                + sum(min(-out, base * ((1 + lam) * z - z**2 / 2) - inside)
                      for z, out, inside in cases))

    return max((lower(Q(i, 100)), i) for i in range(81))


def main():
    check(4 * (C - L) > H and C - L < H // 2)
    check(LARGE[:2] == (11, 13) and 11 * 13 > B)
    tail = sum(Q(1, (p - 1)**2) for p in range(107, 2001, 2)
               if all(p % k for k in range(2, isqrt(p) + 1))) + Q(1, 2 * 1999)
    check(tail < Q(1, 500))
    print("Odd-prime tail upper bound in millionths:", tail * 10**6 // 1 + 1)
    check_cos_tail()
    print("For each S report (lambda*100, floor(1e6*bound)) for simple,"
          " refined, alpha=187/200 and alpha=9/10")
    for mask in range(8):
        selected = tuple(p for j, p in enumerate(SMALL) if mask & (1 << j))
        row = []
        for refined, alpha, budget in ((False, Q(1), 135), (True, Q(1), 69),
                                       (True, Q(187, 200), 170), (True, Q(9, 10), 244)):
            bound, i = certificate(selected, refined, alpha)
            check(bound - Q(8 * B**2, H) > -Q(budget, 1000))
            row.append((i, bound * 10**6 // 1))
        print(selected, *row)
    print("All rational checks passed.")


if __name__ == "__main__":
    main()
