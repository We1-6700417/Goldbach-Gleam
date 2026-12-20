import FourFactorParityBridge
import MixedOrthogonality
import MajorArcPairBudget
import PrimePlusFour

open scoped BigOperators
open Finset

namespace MixedCircle
noncomputable section

/-- A one-sided parity bridge for a candidate set whose first coordinate is
already prime.  It is the exact interface needed to turn the PrimePlusFour
sieve into a genuine window prime-pair count. -/
theorem prime_plus_four_pair_budget
    {S : Finset ℕ} {n : ℕ}
    (hS : ∀ p ∈ S,
      p ∈ I.filter Nat.Prime ∧ 1 < n-p ∧
        ArithmeticFunction.cardFactors (n-p) ≤ 4)
    {C L T : ℕ}
    (hC : C ≤ S.card)
    (hL : |∑ p ∈ S, (ArithmeticFunction.liouville (n-p) : ℝ)| ≤ (L : ℝ))
    (hT : (S.filter
      (fun p => ArithmeticFunction.cardFactors (n-p) = 3)).card ≤ T)
    : (((C : ℝ) - L - 2*T) / 2 : ℝ) ≤ ((pairs n).card : ℝ) := by
  have hS' : ∀ p ∈ S, 1 < n-p ∧
      ArithmeticFunction.cardFactors (n-p) ≤ 4 := by
    intro p hp
    exact (hS p hp).2
  have hT' : ((S.filter
      (fun p => ArithmeticFunction.cardFactors (n-p) = 3)).card : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast hT
  have hcount := MixedCircle.Wheel.FourWindow.four_factor_prime_count_lower
    S n hS' (C := C) (L := L) (T := T) hC hL hT'
  have hsub : S.filter (fun p => Nat.Prime (n-p)) ⊆ pairs n := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hs := hS p hp'.1
    exact Finset.mem_filter.mpr ⟨hs.1, hp'.2⟩
  have hcard : ((S.filter (fun p => Nat.Prime (n-p))).card : ℝ) ≤
      ((pairs n).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcount.trans hcard

/-- The PrimePlusFour count from the paper would close the 0.73H branch if
its remaining Liouville and three-factor losses total less than 9e13. -/
theorem prime_plus_four_numeric_budget :
    ((644252473989810 : ℝ) - 50000000000000 -
      20000000000000) / 2 ≥ 277000000000000 := by
  norm_num

/- A fully instantiated closure certificate.  It keeps the analytic inputs
   as hypotheses, while making the exact numerical loss budget explicit. -/
theorem prime_plus_four_budget_instantiated
    {S : Finset ℕ} {n : ℕ}
    (hS : ∀ p ∈ S,
      p ∈ I.filter Nat.Prime ∧ 1 < n-p ∧
        ArithmeticFunction.cardFactors (n-p) ≤ 4)
    (hC : 644252473989810 ≤ S.card)
    (hL : |∑ p ∈ S, (ArithmeticFunction.liouville (n-p) : ℝ)| ≤
      (50000000000000 : ℝ))
    (hT : (S.filter
      (fun p => ArithmeticFunction.cardFactors (n-p) = 3)).card ≤
      20000000000000) :
    (277000000000000 : ℝ) ≤ ((pairs n).card : ℝ) := by
  have hbridge := prime_plus_four_pair_budget hS
    (C := 644252473989810) (L := 50000000000000)
    (T := 20000000000000) hC hL hT
  calc
    (277000000000000 : ℝ) ≤
        ((644252473989810 : ℝ) - 50000000000000 -
          2 * 20000000000000) / 2 := by norm_num
    _ ≤ ((pairs n).card : ℝ) := hbridge

/- The natural candidate set produced by `PrimePlusFour.good` satisfies the
   structural hypotheses of the parity bridge.  This is the part that is
   unconditional in the formal development. -/
theorem prime_plus_four_good_spec {n : ℕ}
    (hn : n ∈ Finset.Icc L C) :
    ∀ p ∈ MixedCircle.PrimePlusFour.good n (I.filter Nat.Prime),
      p ∈ I.filter Nat.Prime ∧ 1 < n-p ∧
        ArithmeticFunction.cardFactors (n-p) ≤ 4 := by
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hi : p ∈ I := (Finset.mem_filter.mp hp'.1).1
  have hj := (reflection hn hi).2
  have hqpos : 1 < n-p := by
    have hlow := (Finset.mem_Icc.mp hj).1
    have hLH : 1 < L - H := by
      norm_num [L, H]
    exact lt_of_lt_of_le hLH hlow
  exact ⟨hp'.1, hqpos, hp'.2⟩

/- The previous certificate specialized to the canonical candidate set.  This
   makes the three missing analytic inputs explicit without hiding the set
   behind an existential witness. -/
theorem prime_plus_four_good_budget_instantiated {n : ℕ}
    (hn : n ∈ Finset.Icc L C)
    (hC : 644252473989810 ≤
      (MixedCircle.PrimePlusFour.good n (I.filter Nat.Prime)).card)
    (hL : |∑ p ∈ MixedCircle.PrimePlusFour.good n (I.filter Nat.Prime),
      (ArithmeticFunction.liouville (n-p) : ℝ)| ≤
      (50000000000000 : ℝ))
    (hT : ((MixedCircle.PrimePlusFour.good n (I.filter Nat.Prime)).filter
      (fun p => ArithmeticFunction.cardFactors (n-p) = 3)).card ≤
      20000000000000) :
    (277000000000000 : ℝ) ≤ ((pairs n).card : ℝ) := by
  exact prime_plus_four_budget_instantiated
    (prime_plus_four_good_spec hn) hC hL hT

/- The weighted PrimePlusFour estimate can be converted to an unweighted
   candidate count with no additional sieve input.  This isolates the exact
   analytic quantity whose lower bound would imply the cardinality hypothesis
   used above. -/
theorem prime_plus_four_good_card_of_weighted_lower
    {n : ℕ} {T : Finset ℕ}
    (hn : n ∈ Finset.Icc L C)
    (ht : T ⊆ I.filter Nat.Prime)
    {D : ℝ}
    (hD : D ≤ ∑ x ∈ T, Real.log (x : ℝ) *
      PrimePlusFour.pay (n-x)) :
    (42 * D / (1763.35 : ℝ)) ≤
      ((PrimePlusFour.good n T).card : ℝ) := by
  have hmass := PrimePlusFour.weighted_mass hn ht
  have hleft : 42 * D ≤
      ∑ x ∈ PrimePlusFour.good n T,
        Real.log (x : ℝ) * Real.log ((n-x : ℕ) : ℝ) := by
    exact (mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 42)).trans
      hmass
  have hup :
      (∑ x ∈ PrimePlusFour.good n T,
        Real.log (x : ℝ) * Real.log ((n-x : ℕ) : ℝ)) ≤
      1763.35 * ((PrimePlusFour.good n T).card : ℝ) := by
    have hterm : ∀ x ∈ PrimePlusFour.good n T,
        Real.log (x : ℝ) * Real.log ((n-x : ℕ) : ℝ) < (1763.35 : ℝ) := by
      intro x hx
      have hxt : x ∈ T := (Finset.mem_filter.mp hx).1
      have hxi : x ∈ I := (Finset.mem_filter.mp (ht hxt)).1
      exact (pair_weight_bounds hn hxi).2
    calc
      (∑ x ∈ PrimePlusFour.good n T,
          Real.log (x : ℝ) * Real.log ((n-x : ℕ) : ℝ)) ≤
          ∑ _x ∈ PrimePlusFour.good n T, (1763.35 : ℝ) := by
        exact Finset.sum_le_sum (fun x hx => (hterm x hx).le)
      _ = 1763.35 * ((PrimePlusFour.good n T).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1763.35)).mpr
  linarith

/- Numerical specialization of the previous bridge.  It records the exact
   weighted lower bound needed to recover the paper-level candidate count. -/
theorem prime_plus_four_good_card_threshold
    {n : ℕ} {T : Finset ℕ}
    (hn : n ∈ Finset.Icc L C)
    (ht : T ⊆ I.filter Nat.Prime)
    (hD : ((644252473989810 : ℝ) * 1763.35 / 42) ≤
      ∑ x ∈ T, Real.log (x : ℝ) * PrimePlusFour.pay (n-x)) :
    (644252473989810 : ℝ) ≤
      ((PrimePlusFour.good n T).card : ℝ) := by
  have h := prime_plus_four_good_card_of_weighted_lower hn ht hD
  calc
    (644252473989810 : ℝ) =
        42 * ((644252473989810 : ℝ) * 1763.35 / 42) / 1763.35 := by
          norm_num
    _ ≤ ((PrimePlusFour.good n T).card : ℝ) := h

end
end MixedCircle

#print axioms MixedCircle.prime_plus_four_pair_budget
#print axioms MixedCircle.prime_plus_four_numeric_budget
#print axioms MixedCircle.prime_plus_four_budget_instantiated
