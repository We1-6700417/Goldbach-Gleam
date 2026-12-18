# A shifted and in-range complement certificate

`lean/scratch/mixed-circle/NearbyGood.lean` now compiles with the pinned Lean
toolchain. It derives from the seven-step box descent that for every natural
`n` there is a shift `q ≤ 8*(width-1)` with

```
-H/4 < smooth 0 (n + 2*q).
```

The file also proves the useful bounded version

```
n ∈ [L, C - 16*(width-1)]
→ ∃ m ∈ [L,C], -H/4 < smooth 0 m.
```

This is a genuine in-range existence statement for the complement coefficient
on the lower subrange. It still does not give the same inequality at the
original `n`, and it leaves the upper strip of width
`16*(width-1) = 240000000000000000` untreated. Thus it strengthens the
average route while making the remaining translation and endpoint gaps
explicit.
