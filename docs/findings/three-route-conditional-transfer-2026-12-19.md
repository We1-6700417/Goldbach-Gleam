# Three-route conditional transfer certificate

Date: 2026-12-19

`lean/scratch/mixed-circle/ThreeRouteConditional.lean` compiles with Lean
4.36.0.  It packages the pointwise minor-arc route in the exact notation of
the frozen target.

For `n` and `n+2q` in `[L,C]`, suppose the phase-weighted integral obeys

```text
∫_outside ‖integrand n t‖ ‖step t^q - 1‖ dt ≤ δ.
```

If the shifted signed coefficient is larger than `-H/4 + δ`, then the
original signed coefficient is larger than `-H/4`.  The proof uses the exact
identity `integrand (n+2q) = integrand n * step^q`, linearity of the integral,
and the previously checked equality between the signed complement and
`smooth 0 n`.

The file also gives a version with a margin `η ≥ δ`.  This isolates the
remaining minor-arc obligation as a quantitative weighted cancellation bound.
The elementary uniform estimate `‖step^q-1‖ ≤ 2` does not make that budget
small enough, so it cannot close the target by itself.
