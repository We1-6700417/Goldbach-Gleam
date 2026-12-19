# Three-route progress report

Date: 2026-12-19

## Route 1: exact-window prime pairs

The reflected admissible `p` range is exactly `I`, which has `5·10^17`
integer positions and `2.5·10^17` odd positions. The corrected sampling
experiment gives estimates between `3.5925·10^14` and `8.88·10^14` at
five selected targets. The earlier extrapolation incorrectly counted all
positions when only odd positions were sampled. See the
[pointwise comparison](window-pair-route-2026-12-19.md).

For those five targets, Lean verifies four distinct pairs per target
and a weighted mass of at least `6948.32` each. The estimates above
are heuristic. No uniform lower bound of the required scale follows.

## Route 2: major arcs

`MajorArcTrivialBound.lean` proves the uniform energy estimate

```
|coeff U n| ≤ 117 H
```

for every measurable `U ⊆ [0,1]`. For `U=M(105)` this is about
`1.17·10^20`. The first conditional bridge used `5.000005536·10^17`,
a factor of about `234` smaller. A budget depending on the divisors of n
is needed to accommodate the much larger values at L+2 and C.

## Route 3: direct complement

`MinorDirectCoarse.lean` proves the direct lower bound `-117H` and a finite
countermodel showing that the existing average box inequalities do not imply
the pointwise threshold `-H/4`. `NearbyGood.lean` strengthens this by proving
many shifted good positions and an in-range even witness for the lower
subrange. The witness can be shifted by up to
`16(width-1)=2.4·10^17`, so it does not identify the original target.

## Joint conclusion

The exact Fourier reduction and all elementary numerical bridges are now
kernel checked. The unresolved obligation is genuinely binary and pointwise.
The count-based proof needs a simultaneous lower bound on the prime-pair
mass and upper bound on the major-arc coefficient at each target. A direct
pointwise lower bound on the signed complement would suffice on its own.

The official target file remains unchanged. The true prime-pair lower
bound is still missing.
