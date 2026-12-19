# Joint budget bridge for the two unresolved inputs

`lean/scratch/mixed-circle/PairBudgetGeneral.lean` is kernel-checked with the
pinned Lean 4.36.0 toolchain.  It proves the following reusable implication.

For a target `n`, let `A` be any upper bound for the exact `M(105)` coefficient
and let `P` be any lower bound for the number of prescribed-window prime pairs.
If

```text
coeff(M(105), n) < A,
P ≤ pairs(n).card,
A - H/4 < 1737.08 * P,
```

then the requested signed-complement inequality follows.

This form is more flexible than the earlier fixed threshold bridge.  The
corrected continuous model suggests `A/H` around `0.66–0.72` at representative
points, so the pointwise pair count and the major-arc upper bound must be
budgeted together.  Neither the existing AP estimate nor the current window
probe supplies those two pointwise inputs.
