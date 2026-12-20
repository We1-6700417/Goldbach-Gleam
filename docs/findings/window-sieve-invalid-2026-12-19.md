# Audit of an invalid pointwise sieve claim

An online preprint titled *A Sieve-Theoretic Reformulation of the Goldbach
Conjecture* claims a pointwise inequality

\[
  1_{\{n-m,n+m\text{ both prime}\}}
  \ge S_-(n,m)S_+(n,m),
\]

where each `S_\pm` is a positive product of local factors
\(\prod_{3\le p\le\sqrt{n\pm |m|}}(1-1/(p-1))\).  This implication is
false.  The products describe a sieve density or an averaged surviving
proportion.  They are positive even when the particular integer being
sieved is composite.

The explicit parity-compatible counterexample is `n = 24`, `m = 9`.  The
separation condition used in the preprint holds because
\(n-|m|=15>\sqrt{33}=\sqrt{n+|m|}\), and `m` lies in the half-window.
However, `n-m=15` and `n+m=33` are both composite, so the left side is zero.
The odd primes up to the two square-root cutoffs are `3` and `5`, hence

\[
S_-(24,9)=S_+(24,9)=
\left(1-\frac1{3-1}\right)\left(1-\frac1{5-1}\right)=\frac38,
\qquad S_-(24,9)S_+(24,9)=\frac9{64}>0.
\]

Therefore the claimed termwise inequality, and the subsequent sum lower
bound for windowed Goldbach pairs, cannot be used for the present problem.
It does not provide a pointwise lower bound for the prescribed prime window.
