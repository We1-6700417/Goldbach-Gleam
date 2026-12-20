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

The closest allowed modules were audited explicitly.  `FiniteWeightedLiouvilleSelector`
gives an exact identity only when every reflected value has at most two prime
factors.  `FiniteWeightedSieveFactorCap` proves a factor-count cap for one
integer from local divisibility hypotheses, and the `FiniteChenDistinctFactor*`
modules provide Chen-type decompositions or upper bounds.  None supplies a
uniform estimate for the `PrimePlusFour.good` set in this problem.

The source now also contains `prime_plus_four_budget_instantiated`.  Under
exactly these three numerical hypotheses it derives the explicit
kernel-checked conclusion
\[
  277000000000000\le
  \#\{p\in I:p,n-p\text{ prime}\}.
\]
Consequently the remaining gap is isolated in the Liouville cancellation and
the `Omega=3` count.  A scan of the allowed Goldbach modules found no theorem
providing either estimate.

The source also contains `prime_plus_four_good_spec`, which verifies the
window and positivity hypotheses for the canonical candidate set
`PrimePlusFour.good n (I.filter Nat.Prime)`, and
`prime_plus_four_good_budget_instantiated`, which applies the numerical
certificate directly to that set.  Both were checked with Lean 4.36.0 using
the repository `LEAN_PATH`; the theorem only uses the standard classical
axioms reported by Lean.  The specialization still assumes the candidate
cardinality, Liouville, and three-factor budgets above.

Finally, `prime_plus_four_good_card_of_weighted_lower` proves the conversion

\[
  D\le\sum_{x\in T}\log x\,\mathrm{pay}(n-x)
  \quad\Longrightarrow\quad
  \frac{42D}{1763.35}\le
  \#\mathrm{good}(n,T),
\]

for every `T` of prime first coordinates in `I`.  This is a kernel-checked
bridge from the weighted sieve output to the candidate-cardinality budget.
It does not provide the needed lower bound `D` itself.

The numerical specialization `prime_plus_four_good_card_threshold` records
the exact threshold

\[
 D\ge 644252473989810\cdot1763.35/42
\]

that is sufficient for the paper-level cardinality.  Its hypothesis remains
an unproved weighted-sieve input.

For reproducibility, the current Python certificate prints the four-factor
parameters `rho=0.346874042` and `c=1.718662927`.  Reusing the same estimate
with a three-factor target gives `rho=-0.448042883`, so that attempted route
does not yield a positive lower bound.  These decimal outputs are diagnostic
only and are not imported as Lean hypotheses.

