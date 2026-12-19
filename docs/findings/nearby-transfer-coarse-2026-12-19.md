# Coarse variation bound for the nearby-point route

`NearbyTransferCoarse.lean` is kernel-checked with Lean 4.36.0.  From the
uniform box estimate it proves, for all indices `n,m`,

```text
|smooth 0 n - smooth 0 m| ≤ 234 H.
```

This is the only unconditional transfer estimate currently available from
the box argument.  It is much larger than the `H/4` target threshold, even
when `m` is within the all-range distance
`16*(width-1)`.  A useful pointwise upgrade would require a genuinely local
bound on the actual coefficients, or a direct arithmetic estimate for the
prime-pair mass.
