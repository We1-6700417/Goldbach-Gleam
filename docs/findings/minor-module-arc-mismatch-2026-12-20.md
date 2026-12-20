# Minor-arc module mismatch

The local theorem `Conjectures.Goldbach.UnconditionalMinorFiveSixths` uses
major arcs with denominators up to

```text
Q n = floor((n : ℝ)^(1/3))
```

and a corresponding Vaughan-type estimate outside those arcs.  The frozen
finite-circle target uses the fixed set `arcs 1050`, whose denominators are at
most 1050 and whose widths are `1050/(d*H)`.

The kernel-checked theorem
`lean/scratch/mixed-circle/ArcDenominatorGap.lean` gives a concrete mismatch:

```text
(1 / 1051 : ℝ) ∈ unit
and
(1 / 1051 : ℝ) ∉ arcs 1050.
```

The proof is elementary.  If `1/1051` belonged to `arcs 1050`, then for some
`1 ≤ d ≤ 1050` and `0 ≤ a ≤ d` one would have

```text
|1/1051 - a/d| ≤ 1050/(d*H).
```

The integer `d - 1051*a` is nonzero, so the left side is at least
`1/(1051*d)`, while the right side is strictly smaller because `H=10^18`.

Therefore the unconditional five-sixths estimate cannot be applied directly
to the complement of `arcs 1050`.  A transfer theorem comparing these two arc
sets, with an explicit integral error, is missing.  This is independent of the
already identified average-to-pointwise obstruction.
