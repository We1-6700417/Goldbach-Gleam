# Formal necessity certificate for the finite-circle mixed target

The file `lean/scratch/mixed-circle/NecessitySmall.lean` compiles with Lean 4.36.0 and the full path recorded in `logs/mixed-circle/lean-path.txt`.

It proves three statements inside `MixedCircle`.

- `target_implies_mass_pos` says that, assuming the already isolated major-arc floor
  `H / 4 ≤ coeff (arcs 105) n`, the requested signed complement inequality implies
  `0 < mass n`.
- `target_implies_pair` extracts nonemptiness of the exact finite pair set `pairs n`.
- `target_implies_window_pair` extracts a witness `p` with `p ∈ I`, `p.Prime`, and
  `(n-p).Prime`.

The proof uses the kernel-checked identity from `MixedOrthogonality.lean` and elementary
ordered-field reasoning. An axiom print reports only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound` dependencies.

This is a necessity certificate, not a proof of the original target. The missing premise is
a pointwise theorem supplying the exact-window prime pair for every even `n` in the target
range, or an equivalent pointwise mixed minor-arc estimate. The official target still has
`imports=[]` and remains a `sorry` template.
