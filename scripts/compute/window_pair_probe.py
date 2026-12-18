"""Heuristic probe for the prescribed-window prime-pair count.

This deliberately does *not* claim a proof.  It samples odd p in
I=(H/2,H] and uses deterministic Miller--Rabin for 64-bit integers to
estimate the density of pairs (p,n-p), for a few target values n.  The
result is useful for checking the numerical scale of the required
pointwise bound before attempting a theorem.
"""
from __future__ import annotations

import argparse
import math
import random
import time

H = 10**18
L = 13 * 2**58
C = 4 * 10**18

# Deterministic for every unsigned 64-bit input.
MR_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime_64(n: int) -> bool:
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in MR_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pair_range(n: int) -> tuple[int, int]:
    """Return the p-range after intersecting I with n-J."""
    j_lo, j_hi = L - H, C - H // 2 - 1
    return max(H // 2 + 1, n - j_hi), min(H, n - j_lo)


def probe(n: int, samples: int, rng: random.Random) -> tuple[int, int, int]:
    lo, hi = pair_range(n)
    if lo > hi:
        return 0, 0, 0
    p_hits = pair_hits = 0
    for _ in range(samples):
        p = rng.randrange(lo, hi + 1)
        if p % 2 == 0:
            p += 1
            if p > hi:
                p -= 2
        if is_prime_64(p):
            p_hits += 1
            if is_prime_64(n - p):
                pair_hits += 1
    return hi - lo + 1, p_hits, pair_hits


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--samples", type=int, default=200_000)
    parser.add_argument("--seed", type=int, default=20261219)
    args = parser.parse_args()
    targets = (L, L + 2, (L + C) // 2 // 2 * 2, C - 2)
    rng = random.Random(args.seed)
    print("n,range_length,samples,prime_p,pair_hits,estimated_pairs")
    for n in targets:
        started = time.time()
        length, p_hits, pair_hits = probe(n, args.samples, rng)
        estimate = pair_hits * length / args.samples
        print(f"{n},{length},{args.samples},{p_hits},{pair_hits},{estimate:.3f}")
        print(f"# elapsed={time.time()-started:.3f}s", flush=True)


if __name__ == "__main__":
    main()
