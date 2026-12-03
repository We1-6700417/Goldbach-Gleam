"""Sample the signed zero gain from the public Task7beeddf Lean certificate.

Run with the path to Task7beeddf299b6c1a134d9ee3f.lean from goldbach-proofs.
The phase samples use floating point and omit the zero-box error penalties.
The phase-independent old-box mass is computed with exact integers.
"""

import argparse
import math
from pathlib import Path
import re


ORDINATE_COUNT = 10_142
ORDINATE_WIDTH = 44
RADIUS_WIDTH = 24
ORDINATE_SCALE = 10**9
MASS_SCALE = 10**12
MERTENS_COEFFICIENT = 6.836e-6
LAMBDAS = (250001, 300001, 400001, 500001, 700001, 798001, 1000001, 1400001, 2000001)
SAMPLE_POINTS = (10**12, 2 * 10**12, 4 * 10**12, 6 * 10**12, 8 * 10**12, 10**13, 22 * 10**12)


def read_packed_values(source: str, name: str, width: int) -> list[int]:
    literal = re.search(rf"^def {name} : ℕ := 0x([\da-f]+)$", source, re.MULTILINE)
    if literal is None:
        raise ValueError(f"Missing {name} in the public certificate")
    packed = int(literal[1], 16)
    mask = (1 << width) - 1
    values = []
    for _ in range(ORDINATE_COUNT):
        values.append(packed & mask)
        packed >>= width
    if packed:
        raise ValueError(f"Unexpected certificate size for {name}")
    return values


def old_box_mass(centers: list[int], radii: list[int]) -> int:
    """Round up each inverse-height contribution of one conjugate pair per box."""
    numerator = 4 * ORDINATE_SCALE * MASS_SCALE
    mass = 0
    for center, radius in zip(centers, radii, strict=True):
        lower = center - radius - 1
        if lower <= 0:
            raise ValueError("A zero box reaches the real axis")
        mass += (numerator + lower - 1) // lower
    return mass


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
    source = args.lean_file.read_text(encoding="utf-8")
    centers = read_packed_values(source, "ordTLit", ORDINATE_WIDTH)
    if not all(first < second for first, second in zip(centers, centers[1:])):
        raise ValueError("Unexpected ordinate ordering")
    radii = read_packed_values(source, "radTLit", RADIUS_WIDTH)
    ordinates = [center / ORDINATE_SCALE for center in centers]
    print(f"{len(ordinates)} ordinates from {ordinates[0]:.9f} to {ordinates[-1]:.9f}")
    print(f"Old-box mass bound before the lambda factor: {old_box_mass(centers, radii)} / {MASS_SCALE}")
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
