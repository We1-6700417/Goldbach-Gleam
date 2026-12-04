"""Bound the large-quotient sum using one factorial and one log per block."""

import argparse

from generate_mertens_log_buckets import BUCKETS, SCALE, ceil_div, log_unit_bounds
from mertens_bucketed_large_probe import mobius_table


def upper_weighted(weight: int, lo: int, hi: int) -> int:
    return weight * (lo if weight < 0 else hi)


def moment_large_upper(anchor: int, lo: int, hi: int, divisor: int) -> tuple[int, int, int]:
    mu = mobius_table(hi)
    buckets = [log_unit_bounds(i, BUCKETS) for i in range(BUCKETS, 2 * BUCKETS)]
    two_lo, two_hi = log_unit_bounds(2, 1)
    pi_lo = 2069265598652670 // 2
    pi_hi = ceil_div(2069265634491249, 2)
    total, total_remainder, count = 0, 0, 0
    left = lo + 1
    while left <= hi:
        right = min(left + max(1, left // divisor) - 1, hi)
        q = anchor // right
        delta = anchor // left - q
        weight, moment, positive = 0, 0, 0
        for d in range(left, right + 1):
            w = mu[d]
            weight += w
            if w:
                moment += w * (anchor // d - q)
                positive += w > 0

        exponent = q.bit_length() - 1
        step = 1 << exponent
        bucket = BUCKETS * q // step
        bucket_lo, bucket_hi = buckets[bucket - BUCKETS]
        residual_lo, residual_hi = log_unit_bounds(BUCKETS * q, bucket * step, terms=2)
        log_lo = exponent * two_lo + bucket_lo + residual_lo
        log_hi = exponent * two_hi + bucket_hi + residual_hi
        factor_lo = (2 * q + 1) * log_lo // 2 - SCALE * q + pi_lo
        factor_hi = ceil_div((2 * q + 1) * log_hi, 2) - SCALE * q + pi_hi + ceil_div(SCALE, 12 * q)
        remainder = ceil_div(SCALE * positive * delta**2, q)
        total += upper_weighted(weight, factor_lo, factor_hi)
        total += upper_weighted(moment, log_lo, log_hi) + remainder
        total_remainder += remainder
        count += 1
        left = right + 1
    return total, total_remainder, count


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("anchor", type=int)
    parser.add_argument("lo", type=int)
    parser.add_argument("hi", type=int)
    parser.add_argument("divisor", type=int)
    args = parser.parse_args()
    if not 0 <= args.lo < args.hi <= args.anchor or args.divisor < 1:
        parser.error("require 0 <= lo < hi <= anchor and a positive divisor")
    print(*moment_large_upper(args.anchor, args.lo, args.hi, args.divisor), sep="\n")


if __name__ == "__main__":
    main()
