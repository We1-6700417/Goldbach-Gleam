# Exact window geometry certificate

`lean/scratch/mixed-circle/WindowGeometry.lean` compiles with Lean 4.36.0.
It proves the two geometric facts used by the numerical route:

* for every `L ≤ n ≤ C`, every `p ∈ I` has `n-p ∈ J`, so the reflected
  admissible range is exactly `I`, and
* `I.card = H/2 = 500000000000000000`.

The first fact is the exact endpoint audit behind the mixed projection. The
second gives the five-hundred-quadrillion candidate positions used by the
prime-pair probe. Neither statement asserts primality or pair correlation.
