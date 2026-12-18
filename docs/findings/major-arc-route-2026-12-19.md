# Major-arc upper-bound route

Date: 2026-12-19

## A verified local result

`lean/scratch/mixed-circle/MajorArcTrivialBound.lean` compiles with Lean
4.36.0 and proves, for every measurable `U ⊆ [0,1]` and every frequency
`n`,

```
|coeff U n| ≤ 117 * H = 117000000000000000000.
```

The proof uses the exact finite Parseval energy estimate already established
for the two windows and

```
‖S_I(t) S_J(t)‖ ≤ ‖S_I(t)‖² + ‖S_J(t)‖²/4.
```

It is therefore a genuine kernel-checked bound, including `U = M(105)`.

## Quantified obstruction

The pointwise bridge needs

```
coeff(M(105), n) < 1737.08 * 143920000000000 + H/4
                   = 500000553600000000.
```

The absolute-value/energy bound is about `234` times too large.  Hence a
major-arc proof must exploit arithmetic cancellation on the rational arcs,
rather than only Parseval and absolute values.  The result is useful as a
checked baseline and rules out the simplest direct norm estimate.

## Remaining required input

One needs a uniform finite AP estimate for both windows, followed by a signed
major-arc expansion and an explicit error budget below roughly `5.0e17`.
The existing BMOR modules are conditional inputs for one-variable von
Mangoldt sums and do not yet supply this mixed-window coefficient.
