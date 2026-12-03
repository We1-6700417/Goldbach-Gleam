"""Recompute the integer upper numerator of a cached large-quotient block."""

import argparse
from collections.abc import Iterator
from math import isqrt

from generate_mertens_log_buckets import BUCKETS, SCALE, ceil_div, log_unit_bounds


def mobius_table(limit: int) -> list[int]:
    values = [0] * (limit + 1)
    values[1] = 1
    composite = bytearray(limit + 1)
    primes = []
    for n in range(2, limit + 1):
        if not composite[n]:
            primes.append(n)
            values[n] = -1
        for p in primes:
            multiple = n * p
            if multiple > limit:
                break
            composite[multiple] = 1
            if n % p == 0:
                break
            values[multiple] = -values[n]
    return values


def large_block_terms(anchor: int, lower: int, upper: int) -> Iterator[int]:
    table = mobius_table(upper)
    cached = [log_unit_bounds(b, BUCKETS) for b in range(BUCKETS, 2 * BUCKETS)]
    two_lo, two_hi = log_unit_bounds(2, 1)
    # These are the same rational bounds for log(2π) as in PsiScaledFactorial.
    pi_lo = 2069265598652670 // 2
    pi_hi = ceil_div(2069265634491249, 2)
    for divisor in range(lower + 1, upper + 1):
        weight = table[divisor]
        if weight == 0:
            yield 0
            continue
        quotient = anchor // divisor
        power = quotient.bit_length() - 1
        denominator = 1 << power
        bucket = BUCKETS * quotient // denominator
        bucket_lo, bucket_hi = cached[bucket - BUCKETS]
        remainder_lo, remainder_hi = log_unit_bounds(
            BUCKETS * quotient, bucket * denominator, terms=2
        )
        coefficient = 2 * quotient + 1
        main_lo = power * two_lo + bucket_lo + remainder_lo
        main_hi = power * two_hi + bucket_hi + remainder_hi
        if weight < 0:
            term = coefficient * main_lo // 2 + pi_lo
        else:
            term = ceil_div(coefficient * main_hi, 2) + pi_hi + ceil_div(SCALE, 12 * quotient)
        yield weight * (term - SCALE * quotient)


def large_block_upper(anchor: int, lower: int, upper: int) -> int:
    return sum(large_block_terms(anchor, lower, upper))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("anchor", type=int)
    parser.add_argument("lower", type=int)
    parser.add_argument("upper", type=int)
    args = parser.parse_args()
    if args.anchor < 2 or not (0 <= args.lower < args.upper <= args.anchor // (isqrt(args.anchor) + 1)):
        parser.error("require 0 <= lower < upper <= anchor // (isqrt(anchor) + 1) and anchor >= 2")
    print(large_block_upper(args.anchor, args.lower, args.upper))


if __name__ == "__main__":
    main()
