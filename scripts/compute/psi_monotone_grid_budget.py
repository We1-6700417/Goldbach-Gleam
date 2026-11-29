"""Estimate the grid size for a uniform monotonicity bound on Chebyshev psi."""

from decimal import Decimal, ROUND_CEILING, localcontext


def interval_count(lo: Decimal, hi: Decimal, coefficient: Decimal, target: Decimal) -> int:
    # From b - a + coefficient * sqrt(b) <= target * sqrt(a), each interval
    # can advance by at most (target - coefficient) / 2 in sqrt(x).
    with localcontext() as context:
        context.prec = 45
        maximum_step = (target - coefficient) / 2
        count = (hi.sqrt() - lo.sqrt()) / maximum_step
        return int(count.to_integral_value(rounding=ROUND_CEILING))


if __name__ == "__main__":
    for lo, hi, coefficient in (
        ("1e15", "1e17", "0.88"),
        ("1e15", "1e17", "0"),
        ("1e17", "1e19", "0"),
    ):
        count = interval_count(Decimal(lo), Decimal(hi), Decimal(coefficient), Decimal("0.94"))
        print(f"[{lo}, {hi}], upper endpoint coefficient {coefficient}: at least {count:,} intervals")
