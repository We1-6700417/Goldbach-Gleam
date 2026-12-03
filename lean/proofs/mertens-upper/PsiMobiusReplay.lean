import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace MertensPsiFactorial

open scoped ArithmeticFunction.Moebius

private def signedPrimeList : List ℕ → ℤ
  | [] => 1
  | p :: tail => if tail.head? = some p then 0 else -signedPrimeList tail

private theorem signedPrimeList_eq (factors : List ℕ) (hs : factors.Pairwise (· ≤ ·)) :
    signedPrimeList factors = if factors.Nodup then (-1 : ℤ) ^ factors.length else 0 := by
  induction factors with
  | nil => simp [signedPrimeList]
  | cons p tail ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hs
    cases tail with
    | nil => simp [signedPrimeList]
    | cons q rest =>
      by_cases hpq : p = q
      · subst q
        simp [signedPrimeList, List.nodup_cons]
      · have hp_lt : p < q := lt_of_le_of_ne (hHead q (by simp)) hpq
        have hp_not : p ∉ q :: rest := by
          intro hp
          rcases List.mem_cons.mp hp with heq | hpRest
          · exact hpq heq
          · exact (Nat.not_le_of_lt hp_lt) ((List.pairwise_cons.mp hTail).1 p hpRest)
        change (if some q = some p then 0 else -signedPrimeList (q :: rest)) = _
        rw [ite_eq_right (fun h => hpq (Option.some.inj h).symm), ih hTail]
        simp only [List.nodup_cons, hp_not, not_false_eq_true, true_and, List.length_cons]
        split <;> simp [pow_succ]

/-- Evaluate the sign and squarefreeness of a sorted prime factor list in one pass. -/
def moebiusReplay (n : ℕ) : ℤ :=
  if n = 0 then 0 else signedPrimeList n.primeFactorsList

theorem moebiusReplay_eq (n : ℕ) : moebiusReplay n = μ n := by
  by_cases hn : n = 0
  · subst n
    simp [moebiusReplay]
  · simp only [moebiusReplay, ite_eq_right hn]
    rw [signedPrimeList_eq _ (Nat.primeFactorsList_sorted n).pairwise]
    by_cases hSquare : Squarefree n
    · rw [ite_eq_left ((Nat.squarefree_iff_nodup_primeFactorsList hn).1 hSquare),
        ArithmeticFunction.moebius_apply_of_squarefree hSquare, ArithmeticFunction.cardFactors_apply]
    · rw [ite_eq_right (fun h => hSquare ((Nat.squarefree_iff_nodup_primeFactorsList hn).2 h)),
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hSquare]

end MertensPsiFactorial
