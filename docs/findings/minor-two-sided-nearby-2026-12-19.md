# Two-sided nearby-good certificate

The verified file `lean/scratch/mixed-circle/NearbyGoodTwoSided.lean` adds a
boundary result to the box-descent route.  For every

```text
n ∈ [L + 16*(width - 1), C]
```

there is an `m ∈ [L,C]` with

```text
m ≤ n
-H/4 < smooth 0 m.
```

The proof starts the existing seven-step descent at
`n - 16*(width-1)`, then uses the even translate supplied by `nearby_good`.
The range check is kernel-verified with the pinned Lean 4.36.0 toolchain.

Together with `nearby_good_in_range` and `nearby_good_even_in_range`, this
shows that the box argument supplies in-range good points in the two
boundary-safe strips.  The all-range refinement in
`NearbyGoodAllRange.lean` removes the apparent central gap by starting at
the fixed base `C-16*(width-1)` whenever `n` lies above that base.  It gives a
good `m` within `16*(width-1)` on both sides of every `n ∈ [L,C]`.
Even where an in-range neighbor exists, it remains an existence statement for
a nearby point.
The descent does not control `smooth 0 n - smooth 0 m`, so it cannot be
converted into the required pointwise inequality at the original `n`.
The abstract two-point countermodel in `MinorDirectCoarse.lean` still applies
to this logical gap.

The lower-side statement is also isolated in
`NearbyGoodAboveTargetFixed.lean`.  It gives, for
`n ∈ [L,C-16*(width-1)]`, an `m ∈ [L,C]` with `n ≤ m` and the same strict
lower bound.  Both files compile with the pinned toolchain.

The finite logical obstruction is formalized in
`NearbyPointwiseObstruction.lean`.  On three indices, the values
`(H,-H,H)` have a good point within distance one of every index, while the
middle value is below `-H/4`.  Thus even a two-sided nearby-good theorem
cannot yield the desired pointwise claim without a separate local regularity
or arithmetic correlation estimate for the actual Fourier coefficients.

Parity-preserving versions are verified in
`NearbyGoodAboveTargetEven.lean`, `NearbyGoodBelowTargetEven.lean`, and
`NearbyGoodAllRangeEven.lean`.  For even input `n`, the neighboring witness
`m` is even as well, and the signed coefficient identity is rewritten back to
`smooth 0 m`.
