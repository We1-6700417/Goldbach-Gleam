# Triple-marginal parity obstruction for the prescribed window

The exact-window route needs a lower bound for

\[
\#\{p\in I:p\text{ prime},\ n-p\text{ prime}\}.
\]

The current finite inputs provide three different marginal bounds for a fixed
candidate position set of size `H/2 = 500000000000000000`.

* the first-window prime edge has size at least `9237000000000000`;
* the reflected-prime edge has size at least `200000000000000`;
* the four-factor sieve edge has size at least `1221000000000000`.

The Lean file `WindowTripleParityObstruction.lean` constructs three subsets of
that universe with exactly these lower bounds and with pairwise disjoint
supports.  Therefore their triple intersection is empty.  The theorem uses
only finite-set cardinality and standard arithmetic, and its kernel check
reports no additional axioms beyond Lean's standard logical axioms.

This is an information-theoretic parity obstruction.  It does not claim that
the actual prime and sieve sets are disjoint.  It proves that the three
available marginal estimates cannot, by themselves, supply the missing
pointwise prime-pair lower bound.  A successful route-one proof needs a
correlation estimate, a direct prime-pair certificate, or an input that crosses
the sieve parity barrier.
