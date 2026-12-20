# Prime-plus-four parity budget

The file `lean/scratch/mixed-circle/PrimePlusFourPairBudget.lean` now
formalizes the one-sided parity bridge for the `PrimePlusFour` route.

Suppose a finite set `S` consists of primes (p\in I), and every reflected
value (q=n-p) has at most four prime factors.  If

\[
|\sum_{p\in S}\lambda(q)|\le L,
\qquad
\#\{p\in S:\Omega(q)=3\}\le T,
\qquad
\#S\ge C,
\]

then Lean proves

\[
\#\{p\in I:p,n-p\text{ prime}\}
\ge \frac{C-L-2T}{2}.
\]

The proof uses the already checked `four_factor_prime_count_lower` and an
explicit subset map into `pairs n`.

The paper-level `PrimePlusFour` count is

\[
C=644252473989810.
\]

To reach the existing `0.73H` major-arc closure threshold of
`277000000000000` pairs, the combined loss must satisfy

\[
L+2T\le 90252473989810.
\]

For example, the trial values (L=5\cdot10^{13}) and
(T=2\cdot10^{13}) give a certified arithmetic margin.  These values are
only a target budget.  No theorem currently proves the required Liouville
sum or three-factor count uniformly for every target (n).

