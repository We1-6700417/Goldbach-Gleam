# Necessary phase budget for route three

Date: 2026-12-18

`lean/scratch/mixed-circle/PhaseBudgetNecessity.lean` compiles with the pinned
Lean 4.36.0 toolchain and the mixed-circle import path. It introduces two
kernel-checked lemmas.

```text
phase_budget_strict_of_bad_target
phase_budget_needed_for_threshold
```

Suppose a target coefficient satisfies

```text
smooth 0 n ≤ -H/4
```

while a shifted coefficient has the good value

```text
-H/4 + δ < smooth 0 (n + 2*q).
```

Then the exact phase-weighted integral from `MinorPhaseVariation`,

```text
∫outside ‖integrand n t‖ ‖step t^q - 1‖ dt,
```

must be strictly larger than `δ`. Otherwise the existing transfer theorem
would imply the target coefficient is strictly above `-H/4`, a contradiction.

This gives a necessary condition for any route-three proof that uses a shifted
good value. It sharpens the earlier numerical threshold in
`MinorPhaseThreshold.lean`. The uniform phase estimate yields at best `80H`,
while the available absolute shifted bound is `40H`. To use that bound as a
good value one would need `δ < 40.25H`, equivalently a normalized budget below
`161/160`; if the target really failed, the weighted phase integral would have
to exceed every such δ. Hence a successful route needs a genuine phase
cancellation estimate, rather than the pointwise inequality
`‖step^q−1‖ ≤ 2`.

The result is a necessary-condition certificate, not a counterexample to the
prime theorem itself.
