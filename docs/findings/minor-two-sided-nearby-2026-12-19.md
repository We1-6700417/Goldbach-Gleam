# Two-sided nearby-point certificate for the minor-arc route

`lean/scratch/mixed-circle/NearbyGoodTwoSided.lean` compiles with the pinned
Lean 4.36.0 toolchain and the full local `LEAN_PATH`.

The existing box-average argument gives a good shifted point above every
target in the lower boundary-safe range.  The new theorem supplies the
complementary statement below every target in the upper boundary-safe range.
Writing

```text
D = 16 * (width - 1),
```

the theorem says that if `n ∈ [L + D, C]`, then there is an `m ∈ [L,C]`
with `m ≤ n` and

```text
-(H : ℝ) / 4 < smooth 0 m.
```

The previously checked `nearby_good_in_range` gives a good `m ≥ n` whenever
`n ∈ [L, C-D]`.  Both results preserve parity because the shift is even.
They still do not establish the inequality at the original `n`, so they do
not close the pointwise complement route.  This is a stronger localization
of the average certificate and makes the remaining issue explicit.
