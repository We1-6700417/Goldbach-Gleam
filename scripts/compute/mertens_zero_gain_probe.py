"""Sample the signed zero gain from the public Task7beeddf Lean certificate.

Run with the path to Task7beeddf299b6c1a134d9ee3f.lean from goldbach-proofs.
This uses floating-point arithmetic and omits the zero-box error penalties.
"""

import argparse
import math
from pathlib import Path
import re


ORDINATE_COUNT = 10_142
ORDINATE_WIDTH = 44
ORDINATE_SCALE = 10**9
MERTENS_COEFFICIENT = 6.836e-6
LAMBDAS = (250001, 300001, 400001, 500001, 700001, 798001, 1000001, 1400001, 2000001)
SAMPLE_POINTS = (10**12, 2 * 10**12, 4 * 10**12, 6 * 10**12, 8 * 10**12, 10**13, 22 * 10**12)


def read_ordinates(lean_file: Path) -> list[float]:
    source = lean_file.read_text(encoding="utf-8")
    literal = re.search(r"^def ordTLit : ℕ := 0x([\da-f]+)$", source, re.MULTILINE)
    if literal is None:
        raise ValueError(f"Missing ordTLit in {lean_file}")
    packed = int(literal[1], 16)
    mask = (1 << ORDINATE_WIDTH) - 1
    ordinates = []
    for _ in range(ORDINATE_COUNT):
        ordinates.append((packed & mask) / ORDINATE_SCALE)
        packed >>= ORDINATE_WIDTH
    if packed or not all(first < second for first, second in zip(ordinates, ordinates[1:])):
        raise ValueError("Unexpected ordinate ordering or certificate size")
    return ordinates


def sample_margin(x: int, lam: int, ordinates: list[float]) -> tuple[float, float, float]:
    log_x = math.log(x)
    root_x = math.sqrt(x)
    zero_sum_bound = lam / (lam - 0.5) * (
        math.log((lam - 0.5) / math.pi) ** 2 / (2 * math.pi) + 0.32
    )
    required_gain = (
        zero_sum_bound + 1.0941 + (1 / (lam - 1) - MERTENS_COEFFICIENT) * root_x + 3 / root_x
    )
    gains = []
    for ordinate in ordinates:
        zero = complex(0.5, ordinate)
        coefficient = lam / (zero * (lam - zero))
        phase = ordinate * log_x
        real_part = coefficient.real * math.cos(phase) - coefficient.imag * math.sin(phase)
        gains.append(2 * (abs(coefficient) + real_part))
    total_gain = math.fsum(gains)
    return total_gain - required_gain, total_gain, required_gain


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_file", type=Path)
    args = parser.parse_args()
    ordinates = read_ordinates(args.lean_file)
    print(f"{len(ordinates)} ordinates from {ordinates[0]:.9f} to {ordinates[-1]:.9f}")
    print(f"{'x':>14} {'lambda':>8} {'gain':>10} {'required':>10} {'margin':>10}")
    for x in SAMPLE_POINTS:
        (margin, gain, required), lam = max((sample_margin(x, n, ordinates), n) for n in LAMBDAS)
        print(f"{x:>14.2e} {lam:>8d} {gain:>10.4f} {required:>10.4f} {margin:>10.4f}")
    left_endpoint = SAMPLE_POINTS[0]
    log_x = math.log(left_endpoint)
    baseline = (3 * log_x + 6) / (8 * math.pi * math.sqrt(left_endpoint))
    allowance = MERTENS_COEFFICIENT / log_x
    print(f"Standard RH estimate near the lower endpoint: {baseline:.5e}")
    print(f"Target allowance near the lower endpoint:      {allowance:.5e}")


if __name__ == "__main__":
    main()
