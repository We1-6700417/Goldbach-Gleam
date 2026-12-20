# Three-route input bridge

The source `lean/scratch/mixed-circle/ThreeRouteInputBridge.lean` now
composes two previously separate kernel-checked interfaces.  For every target
`n`, the canonical `PrimePlusFour.good` set is enough to prove the required
window pair count once the following three hypotheses are supplied:

* at least `644252473989810` candidates,
* a Liouville sum bound of `5·10^13`,
* at most `2·10^13` candidates with exactly three prime factors.

Together with the pointwise major-arc bound

```text
coeff (arcs 105) n < 0.73 H
```

the theorem `signed_of_major_and_prime_plus_four` concludes the original
signed-complement inequality.  This is a genuine composition of the window
route and the major-arc route.  The phase-sensitive minor route remains an
independent alternative through `signed_of_three_route_inputs`.

The theorem is conditional on the three stated sieve inputs.  No claim is
made that the current official modules prove them uniformly.
