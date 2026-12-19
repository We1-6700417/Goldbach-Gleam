# Many nearby good points across the full target range

`ManyNearbyGoodAllRangeEven.lean` is kernel-checked with Lean 4.36.0.
It strengthens the all-range witness theorem.  For every even
`n ∈ [L,C]`, it produces a finite set `T` of at least
`29600000000000` indices of the form

```text
m = b + 2*s + 2*j
```

such that every corresponding `m` is even, lies in `[L,C]`, satisfies

```text
|m-n| ≤ 16*(width-1),
```

and obeys the desired signed-complement lower bound at `m`.

This uses the full counting conclusion of `many_smooth`, rather than merely
selecting one good point.  It still does not control the value at `n` itself.
The remaining requirement is a local correlation or regularity estimate for
the actual Fourier coefficient sequence strong enough to transfer this large
nearby set to the original target.
