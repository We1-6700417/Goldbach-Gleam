# Audit of official binary/window inputs

This note checks whether an existing Goldbach research-desk theorem can be
instantiated to the present prescribed windows

\[
 I=(H/2,H],\qquad J=[L-H,C-H/2-1],
\]

with (H=10^{18}).

## Binary pointwise input

The official lemma `L-goldbach-binary-pointwise-positivity` has statement

\[
\forall n\ge4, n\text{ even},
\quad
\sum_{p\le n}w(p)w(n-p)>0,
\]

where (w(p)=\log p) for primes and is zero otherwise.  Its research note
identifies this as the pointwise endpoint equivalent to strong Goldbach, and
the lemma remains open.  The stronger `L-goldbach-dyadic-correlation-floor`
asks for a linear lower bound in every dyadic block and is also open.  Neither
statement has a prescribed first-prime interval.

## Central-support extraction

The verified `L-goldbach-central-support-weighted-witness` says that a
positive weighted sum in its central support implies the existence of a prime
pair in that support.  It does not provide positivity or a quantitative lower
bound for the weighted sum.  Thus it cannot supply the pair-count hypothesis
in `PairCountBridge.lean`.

## Chen and moving-window inputs

The official moving-window Chen tasks count a prime plus a number with at most
two prime factors, often with shifted factor windows.  The public task notes
explicitly say that the count includes prime shifts and permits factors outside
the strict window.  The strict two-prime replacement is recorded as blocked by
the Selberg parity barrier, even under GRH/Elliott--Halberstam inputs.

The geometric moving window used there is of the form
\[
W(X)=[X+\lfloor X/3\rfloor+1,2X].
\]
At (X=H/2), (W(X)\subset I) is approximately ([2H/3,H]), so it does
not cover all of (I).  A choice (X\approx2H) gives a window overlapping
the lower part of (J) but extends beyond (J).  More importantly, replacing
the (P_2) partner by a prime is exactly the unresolved parity step.

## Finite verification

The published computation through (4\cdot10^{18}) supplies an unrestricted
Goldbach witness for each even integer.  It does not certify that one
summand belongs to (I), and the published minimal-partition data typically
use very small first primes.  A finite certificate for the present problem
would have to verify the restricted sumset (P_I+P_J) for every even target
in an interval containing about (1.26\cdot10^{17}) values.  No such
certificate is among the official inputs.

Consequently, no existing official theorem can be parameter-rewritten into
the required pointwise lower bound
\[
\#\{p\in I:p\text{ and }n-p\text{ prime}\}
\ge143920000000000.

## Why the published finite verification does not transfer

The (4\cdot10^{18}) computation records an unrestricted witness (and in
some versions the smallest prime in one witness) for each even target. A
small witness is usually far below (H/2), so it says nothing about the
restricted sumset (P_I+P_J). To certify the present statement by finite
computation one would need a separate coverage certificate
\[
[L,C]\cap2\mathbb Z\subseteq P_I+P_J,
\]
or a count certificate for every one of the
`126502555013873665` target evens. No such restricted dataset is part of the
published verification.
\]
