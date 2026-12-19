"""Heuristic probe for the prescribed-window prime-pair count.

This deliberately does *not* claim a proof.  It samples odd p in
I=(H/2,H] and uses deterministic Miller--Rabin for 64-bit integers to
estimate the density of pairs (p,n-p), for a few target values n.  The
result is useful for checking the numerical scale of the required
pointwise bound before attempting a theorem.
"""
from __future__ import annotations

import argparse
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


def odd_candidates(n: int) -> range:
    """All potential first primes in the interval, since 2 is below I."""
    lo, hi = pair_range(n)
    return range(lo | 1, hi + 1, 2)


def probe(n: int, samples: int, rng: random.Random) -> tuple[int, int, int]:
    if samples <= 0:
        raise ValueError("samples must be positive")
    candidates = odd_candidates(n)
    if not candidates:
        return 0, 0, 0
    p_hits = pair_hits = 0
    for _ in range(samples):
        p = rng.choice(candidates)
        if is_prime_64(p):
            p_hits += 1
            if is_prime_64(n - p):
                pair_hits += 1
    return len(candidates), p_hits, pair_hits


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--samples", type=int, default=200_000)
    parser.add_argument("--seed", type=int, default=20261219)
    parser.add_argument("--compare-major", action="store_true",
                        help="also print the continuous major-arc model and estimated signed margin")
    args = parser.parse_args()
    if args.samples <= 0:
        parser.error("--samples must be positive")
    if args.compare_major:
        from major_model_probe import calc
    targets = (L, L + 2, (L + C) // 2 // 2 * 2, C - 2, C)
    rng = random.Random(args.seed)
    header = "n,odd_candidates,samples,prime_p,pair_hits,estimated_pairs"
    print(header + (",model_over_H,estimated_margin" if args.compare_major else ""))
    for n in targets:
        started = time.time()
        population, p_hits, pair_hits = probe(n, args.samples, rng)
        estimate = pair_hits * population / args.samples
        row = f"{n},{population},{args.samples},{p_hits},{pair_hits},{estimate:.3f}"
        if args.compare_major:
            model, _ = calc(n)
            row += f",{model:.10f},{1737.08 * estimate / H - model:.6f}"
        print(row)
        print(f"# elapsed={time.time()-started:.3f}s", flush=True)


if __name__ == "__main__":
    main()
