"""Bound the absolute-tail approach at x = 10^12 for every positive-shift smoother.

The integer bounds use the public Lean sine table and old zero boxes, and
the published Hasanalizade–Shen–Wong zero-count estimate. An optional longer
Odlyzko table supplies floating-point diagnostics for higher cutoffs.
"""

import argparse
from fractions import Fraction
from math import ceil, cos, floor, log, sin, sqrt, tau
from pathlib import Path

from generate_mertens_log_buckets import SCALE, log_unit_bounds
from mertens_old_zero_box_tail import (
    CELL_COUNT,
    CELL_WIDTH,
    CENTER_WIDTH,
    HEIGHT_SCALE,
    LOG_SCALE,
    RADIUS_WIDTH,
    TRIG_SCALE,
    ZERO_COUNT,
    ceiling,
    trig_fixed,
    unpack,
)


X = 10**12
ROOT_X = 10**6
LAST_HEIGHT = 300_000
OLD_HEIGHT = 10_000
RESULT_SCALE = 10**12
TARGET_SCALED = 5_716_000_000_000


def log_bounds(numerator: int, denominator: int) -> tuple[int, int]:
    exponent = 0
    while 2 * denominator <= numerator:
        denominator *= 2
        exponent += 1
    main_lo, main_hi = log_unit_bounds(numerator, denominator)
    ln2_lo, ln2_hi = log_unit_bounds(2, 1)
    return main_lo + exponent * ln2_lo, main_hi + exponent * ln2_hi


def zero_count_bounds(height: int) -> tuple[int, int]:
    # For e <= height <= 300000, log(height) < 13, log(log(height)) < 3.
    # Hasanalizade–Shen–Wong, Corollary 1.2, then has absolute error < 12.
    ratio_lo = Fraction(height * 10**7, 62_831_854)
    ratio_hi = Fraction(height * 10**7, 62_831_852)
    log_lo = Fraction(log_bounds(ratio_lo.numerator, ratio_lo.denominator)[0], SCALE)
    log_hi = Fraction(log_bounds(ratio_hi.numerator, ratio_hi.denominator)[1], SCALE)
    count_lo = ratio_lo * (log_lo - 1) - 12
    count_hi = ratio_hi * (log_hi - 1) + 12
    return ceil(count_lo), floor(count_hi)


def tail_lower(start: int) -> int:
    # Each bin (a,b] contributes at least 2/(b+1) per positive ordinate.
    result = 0
    count_hi = zero_count_bounds(start)[1]
    while start < LAST_HEIGHT:
        stop = min(start + start // 40, LAST_HEIGHT)
        next_lo, next_hi = zero_count_bounds(stop)
        result += 2 * RESULT_SCALE * max(0, next_lo - count_hi) // (stop + 1)
        start, count_hi = stop, next_hi
    return result


def old_head_lower(lean_source: str) -> int:
    cells = unpack(lean_source, 'cellTLit', CELL_WIDTH, CELL_COUNT)
    centers = unpack(lean_source, 'ordTLit', CENTER_WIDTH, ZERO_COUNT)
    radii = [r + 1 for r in unpack(lean_source, 'radTLit', RADIUS_WIDTH, ZERO_COUNT)]
    log_lo, log_hi = log_bounds(X, 1)
    log_numerator = log_lo * LOG_SCALE // SCALE
    assert log_hi * LOG_SCALE <= (log_numerator + 2) * SCALE
    assert log_hi < 28 * SCALE
    result = 0
    half = HEIGHT_SCALE // 2
    for center, radius in zip(centers, radii, strict=True):
        assert 0 < center - radius and center + radius <= OLD_HEIGHT * HEIGHT_SCALE
        assert center * log_numerator <= 10**28
        cosine, sine = trig_fixed(cells, center, log_numerator)
        # Upper real part gives lower signed contribution. Trig error <= 1152/TRIG_SCALE.
        numerator = half * (cosine + 1152) + center * (sine + 1152)
        denominator = (half * half + center * center) * TRIG_SCALE
        center_lower = (-2 * RESULT_SCALE * HEIGHT_SCALE * numerator) // denominator
        # Vary the phase holding the denominator at the center, then vary the inverse.
        phase_loss = ceiling(2 * RESULT_SCALE * (28 * radius * LOG_SCALE + 2 * center),
                             LOG_SCALE * center)
        inverse_loss = ceiling(2 * RESULT_SCALE * HEIGHT_SCALE * radius,
                               (center - radius) * center)
        result += center_lower - phase_loss - inverse_loss
    return result


def approximate_higher_heads(path: Path) -> None:
    cutoffs = [10_000, 20_000, 30_000, 40_000, 50_000, 60_000, 80_000, 100_000]
    phase_scale = log(X)
    total = 0.0
    count = 0
    rs_terms = 0
    index = 0
    print('Floating-point diagnostics with the longer ordinate table:')
    print('  cutoff    count     RS terms  signed head + integer tail lower bound')
    with path.open(encoding='ascii') as ordinates:
        for line in ordinates:
            ordinate = float(line)
            while ordinate > cutoffs[index]:
                stop = cutoffs[index]
                print(f'{stop:>8,d} {count:>8,d} {rs_terms:>12,d}'
                      f' {total + tail_lower(stop) / RESULT_SCALE:>12.6f}')
                index += 1
                if index == len(cutoffs):
                    return
            phase = ordinate * phase_scale
            total -= (cos(phase) + 2 * ordinate * sin(phase)) / (0.25 + ordinate**2)
            count += 1
            # Approximate the work of two ordinary Riemann–Siegel signs per box.
            rs_terms += 2 * floor(sqrt(ordinate / tau))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean_file', type=Path)
    parser.add_argument('--ordinates', type=Path)
    args = parser.parse_args()
    count_lo, count_hi = zero_count_bounds(LAST_HEIGHT)
    head = old_head_lower(args.lean_file.read_text(encoding='utf-8'))
    tail = tail_lower(OLD_HEIGHT)
    print(f'N({LAST_HEIGHT}) in [{count_lo}, {count_hi}], 2*N <= {2*count_hi} <= {ROOT_X}')
    print(f'lower numerators at scale {RESULT_SCALE}: head {head}, tail {tail}, sum {head + tail}')
    print(f'Positive-shift absolute-tail estimate >= {(head + tail) / RESULT_SCALE:.9f} at x={X}.')
    assert 2 * count_hi <= ROOT_X
    assert head + tail > TARGET_SCALED + 10**8
    if args.ordinates is not None:
        approximate_higher_heads(args.ordinates)


if __name__ == '__main__':
    main()
