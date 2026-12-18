# Mixed-circle singular-tail search

This is a heuristic check for the finite-circle signed-complement target. It is
not a proof and does not justify an import into the target theorem.

For a prime major arc with denominator `q`, the usual prime-density main term
contains `mu(q)^2 / phi(q)^2`. Thus the normalized truncated singular factor
used by the `B=105` arcs is

```
G_105(n) = sum (q <= 105) mu(q)^2 * c_q(n) / phi(q)^2.
```

The two windows have overlap length exactly `H/2` for every `n` in the target
range after scaling by `H`. Consequently the major-arc model would require
approximately `G_105(n) - S(n) < 1/2`, where

```
S(n) = 2*C_2 * product_{p | n, p > 2} (p-1)/(p-2).
```

A Python search over random divisibility patterns for primes up to `101` found
`G_105(n)-S(n) <= 0.089` in the sampled cases. This gives no counterexample
to the target margin. It also catches an easy modeling error: including
non-squarefree `q` gives large spurious overshoots because the prime main term
vanishes there (`mu(q)=0`).

The search does not control finite-prime errors or minor arcs, so it cannot be
used as a Lean proof of the original statement.
