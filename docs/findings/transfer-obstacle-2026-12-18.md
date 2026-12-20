# Exact box-average transfer obstruction

Date: 2026-12-18

## Kernel-checked statement

`lean/scratch/mixed-circle/TransferObstacle.lean` imports the verified
`BoxAverage` development and proves `average_bound_no_pointwise`. There is a
sequence `f : ℕ → ℝ` such that

```text
∀ j, f j ≤ 117 H
-(18/1000) H ≤ (1/width) * Σ_{j < width} f j
¬ (∀ j < width, -(H/4) < f j).
```

The witness is exact and elementary.

```text
f(0) = -H/4,   f(j) = 0 for j > 0.
```

Its block sum is `-H/4`, so the average is `-H/(4*width)`, which is much
larger than `-(18/1000)H` because `width = 15000000000000000`. Every value is
at most `117H`, while the value at zero lies exactly on the forbidden
threshold.

The file compiles with Lean 4.36.0 using the same mixed-circle `LEAN_PATH` as
`BoxAverage.lean`, with no `sorry`, extra axiom, or unverified declaration.

## Relation to existing obstructions

- `NearbyPointwiseObstruction.lean` shows that a good shifted point within one
  index of each centre does not imply that the centre itself is good. It
  isolates a locality gap.
- `MinorAveragePointwiseObstruction.lean` uses the stronger abstract upper
  bound `40H` and a witness of size `-40H` to show that an average lower bound
  plus a one-sided coefficient bound cannot force the central value.
- `TransferObstacle.lean` uses the exact constants from `BoxAverage` (`117H`,
  `18/1000`, and the full width) and therefore directly audits the current
  seven-step box route. It confirms that the route needs a new phase-regularity
  or arithmetic correlation estimate before its long-block average can be
  converted into the required pointwise statement.

This is a logical obstruction to the transfer step. It is not a counterexample
to the original prime theorem, because the witness need not arise from the
prime exponential sums.
