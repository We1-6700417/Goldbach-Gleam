'''Integer lower bounds for the old zero-box grid just below 10^13.

The table interpretation, 1152 trigonometric error, and coefficient box
perturbation constant 0.073 come from the accepted P7Bee Lean proof.
The local PhaseBoxGain Lean lemma gives the phase-dependent correction.
This program performs exact integer arithmetic. Connecting its finite checks
to the Lean kernel is a separate step.
'''

import argparse
from fractions import Fraction
from math import isqrt
from pathlib import Path
import re


RADIUS_WIDTH = 24
CENTER_WIDTH = 44
CELL_WIDTH = 67
ZERO_COUNT = 10_142
CELL_COUNT = 16_384
HEIGHT_SCALE = 10**9
LOG_SCALE = 10**12
AMPLITUDE_SCALE = 10**15
TRIG_SCALE = 10**12
TWO_PI_SCALED = 6283185307179586476925
LAM = 798001


def unpack(source, name, width, count):
    digits = re.search(rf'^def {name} : ℕ := 0x([\da-f]+)$', source, re.M)[1]
    packed = int(digits, 16)
    mask = (1 << width) - 1
    return [(packed >> (width * index)) & mask for index in range(count)]


def ceiling(numerator, denominator):
    return -(-numerator // denominator)


def sin_fixed(cells, cell_index, fractional):
    local = cell_index % CELL_COUNT
    quadrant = (cell_index // CELL_COUNT) % 4
    if quadrant % 2:
        local = CELL_COUNT - 1 - local
        fractional = TWO_PI_SCALED - fractional
    base_mask = (1 << 40) - 1
    base = cells[local] & base_mask
    slope = cells[local] >> 40
    value = base + slope * fractional // TWO_PI_SCALED
    return -value if quadrant >= 2 else value


def trig_fixed(cells, center, log_numerator):
    phase_remainder = (center * log_numerator) % TWO_PI_SCALED
    index, fractional = divmod(65536 * phase_remainder, TWO_PI_SCALED)
    return sin_fixed(cells, index + CELL_COUNT, fractional), sin_fixed(cells, index, fractional)


def coefficient_fixed(center):
    half = HEIGHT_SCALE // 2
    shifted_lambda = LAM * HEIGHT_SCALE - half
    dd = center * center + half * half
    zz = center * center + shifted_lambda * shifted_lambda
    denominator = dd * zz
    factor = 2 * AMPLITUDE_SCALE * HEIGHT_SCALE
    re_part = factor * (half * zz + shifted_lambda * dd) // denominator
    neg_im_part = factor * center * (zz - dd) // denominator
    magnitude_numerator = factor * LAM * HEIGHT_SCALE
    magnitude = isqrt(magnitude_numerator**2 // denominator)
    return re_part, neg_im_part, magnitude


def paired_gain_lower(cells, center, radius, coeff, log_numerator):
    re_part, neg_im_part, magnitude = coeff
    cos_fixed, sin_fixed_val = trig_fixed(cells, center, log_numerator)
    error = 1152 * (re_part + neg_im_part) + 2 * TRIG_SCALE
    real_lower = (re_part * cos_fixed + neg_im_part * sin_fixed_val - error) // TRIG_SCALE
    imag_upper = ceiling(abs(re_part * sin_fixed_val - neg_im_part * cos_fixed) + error, TRIG_SCALE)
    phase_numerator = log_numerator * radius
    phase_denominator = LOG_SCALE * HEIGHT_SCALE
    linear_loss = ceiling(imag_upper * phase_numerator, phase_denominator)
    quadratic_loss = ceiling((magnitude + 1) * phase_numerator**2, 2 * phase_denominator**2)
    coefficient_loss = ceiling(146 * (magnitude + 1) * radius, 1000 * HEIGHT_SCALE)
    return max(0, magnitude + real_lower - linear_loss - quadratic_loss - coefficient_loss)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean_file', type=Path)
    args = parser.parse_args()
    source = args.lean_file.read_text(encoding='utf8')
    cells = unpack(source, 'cellTLit', CELL_WIDTH, CELL_COUNT)
    centers = unpack(source, 'ordTLit', CENTER_WIDTH, ZERO_COUNT)
    radii = [radius + 1 for radius in unpack(source, 'radTLit', RADIUS_WIDTH, ZERO_COUNT)]
    coeffs = [coefficient_fixed(center) for center in centers]
    curvature = sum(ceiling((coefficient_fixed(center - radius)[2] + 1) * (center + radius)**2,
                            HEIGHT_SCALE**2)
                    for center, radius in zip(centers, radii))
    first, last, step = 29_933_300_000_000, 29_933_620_000_000, 20_000_000
    points = list(range(first, last + 1, step))
    min_gain = min(sum(paired_gain_lower(cells, center, radius, coeff, t)
                       for center, radius, coeff in zip(centers, radii, coeffs))
                   for t in points)
    chord_loss = ceiling(curvature * step**2, 8 * LOG_SCALE**2)
    # Applicable with sqrt(n) >= 3161900 and an upper bound 24.96016 for λ*zeroSumW.
    required = Fraction(2496016, 10**5) + Fraction(112, 100) + 3161900 * (
        Fraction(1, LAM - 1) - Fraction(6836, 10**9))
    gain_available = Fraction(min_gain - chord_loss, AMPLITUDE_SCALE)
    print(f'log grid {first} .. {last} step {step}, all over {LOG_SCALE}')
    print(f'{min_gain=} {chord_loss=} {curvature=}, all over {AMPLITUDE_SCALE}')
    print(f'normalized gain available {float(gain_available):.12f} vs required {float(required):.12f}')
    print(f'exact signed surplus {gain_available - required}')
    assert gain_available >= required


if __name__ == '__main__':
    main()
