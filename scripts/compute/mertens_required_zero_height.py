"""Estimate the zero height required by the public signed Mertens argument.

The input is Odlyzko's zeros6 table, as plain text or gzip. This tool uses
floating point and samples x. Its output is for designing a Lean certificate.
"""

from array import array
import argparse
import gzip
import math
from pathlib import Path


LOWER = 10**12
UPPER = 10**13
ODLYZKO_RADIUS = 4e-9
MERTENS_ALLOWANCE = 6.836e-6
TRANSFER_ALLOWANCE = 1.12


def read_ordinates(path: Path) -> array:
    open_table = gzip.open if path.suffix == ".gz" else open
    with open_table(path, "rt", encoding="ascii") as table:
        ordinates = array("d", (float(line) for line in table if line.strip()))
    if not ordinates or not all(x < y for x, y in zip(ordinates, ordinates[1:])):
        raise ValueError("Expected a nonempty table of increasing positive ordinates")
    if ordinates[0] < 14 or ordinates[0] > 15:
        raise ValueError("Expected the table to start at the first positive zero")
    return ordinates


def required_gain(x: float, lam: int, margin: float) -> float:
    shifted = lam - 0.5
    zero_bound = lam / shifted * (math.log(shifted / math.pi) ** 2 / (2 * math.pi) + 0.32)
    root = math.sqrt(x)
    return zero_bound + TRANSFER_ALLOWANCE + (1 / (lam - 1) - MERTENS_ALLOWANCE) * root + 3 / root + margin


def tested_lambdas(x: float) -> list[int]:
    root = math.sqrt(x)
    return sorted({max(250_001, round(scale * root) + 1) for scale in (0.23, 0.27, 0.31, 0.36, 0.43)})


def paired_gain(lam: int, ordinate: float, sine: float, cosine: float, radius_loss: float) -> float:
    real = ordinate * ordinate + (lam - 0.5) / 2
    imaginary = ordinate * (lam - 1)
    denom_sq = real * real + imaginary * imaginary
    magnitude = lam / math.sqrt(denom_sq)
    value = lam * (real * cosine + imaginary * sine) / denom_sq
    return 2 * max(0.0, magnitude * (1 - radius_loss) + value)


def find_head(x: float, ordinates: array, margin: float) -> tuple[int, float, int, float] | None:
    log_x = math.log(x)
    lambdas = [(lam, required_gain(x, lam, margin)) for lam in tested_lambdas(x)]
    gains = [0.0] * len(lambdas)
    radius_loss = (log_x + 0.3) * ODLYZKO_RADIUS
    for count, ordinate in enumerate(ordinates, start=1):
        phase = ordinate * log_x
        sine, cosine = math.sin(phase), math.cos(phase)
        for i, (lam, requirement) in enumerate(lambdas):
            gains[i] += paired_gain(lam, ordinate, sine, cosine, radius_loss)
            if gains[i] >= requirement:
                return count, ordinate, lam, requirement
    return None


def sparse_count(x: float, ordinates: array, lam: int, margin: float) -> int | None:
    log_x = math.log(x)
    radius_loss = (log_x + 0.3) * ODLYZKO_RADIUS
    gains = []
    for ordinate in ordinates:
        phase = ordinate * log_x
        gains.append(paired_gain(lam, ordinate, math.sin(phase), math.cos(phase), radius_loss))
    gains.sort(reverse=True)
    needed = required_gain(x, lam, margin)
    total = 0.0
    for count, gain in enumerate(gains, start=1):
        total += gain
        if total >= needed:
            return count
    return None


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ordinates", type=Path)
    parser.add_argument("--samples", type=int, default=6)
    parser.add_argument("--margin", type=float, default=0.0)
    parser.add_argument("--left-sparse", action="store_true", help="try selecting the largest individual gains at x=10^12")
    args = parser.parse_args()
    if args.samples < 2 or not math.isfinite(args.margin) or args.margin < 0:
        parser.error("provide at least two sample points and a finite nonnegative margin")
    ordinates = read_ordinates(args.ordinates)
    print(f"{len(ordinates):,} ordinates through height {ordinates[-1]:,.2f}", flush=True)
    print(f"{'x':>14} {'zeros':>10} {'height':>12} {'lambda':>11} {'required':>10}", flush=True)
    for i in range(args.samples):
        x = LOWER * (UPPER / LOWER) ** (i / (args.samples - 1))
        result = find_head(x, ordinates, args.margin)
        if result is None:
            print(f"{x:>14.5e}  No tested prefix met the requirement", flush=True)
            continue
        count, height, lam, required = result
        print(f"{x:>14.5e} {count:>10,d} {height:>12,.2f} {lam:>11,d} {required:>10.4f}", flush=True)
        if i == 0 and args.left_sparse:
            sparse = sparse_count(x, ordinates, lam, args.margin)
            if sparse is not None:
                print(f"At the first sample and this lambda, the largest gains use {sparse:,} zeros", flush=True)


if __name__ == "__main__":
    main()
