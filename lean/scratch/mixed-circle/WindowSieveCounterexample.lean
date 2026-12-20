import Mathlib

/-
  A small kernel-checkable audit of the pointwise step used by an online
  sieve manuscript.  The manuscript replaces the primality indicator by a
  positive product of local sieve factors.  This cannot hold term by term.
-/

theorem window_sieve_termwise_counterexample :
    ¬ ((if Nat.Prime (24 - 9) ∧ Nat.Prime (24 + 9) then (1 : ℝ) else 0) ≥
      ((1 - (1 : ℝ) / (3 - 1)) * (1 - (1 : ℝ) / (5 - 1))) ^ 2) := by
  norm_num [Nat.prime_def_lt]

