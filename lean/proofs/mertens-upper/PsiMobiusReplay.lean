import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Log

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

private theorem moebius_prime_mul {p q : ℕ} (hp : p.Prime) :
    μ (p * q) = if p ∣ q then 0 else -μ q := by
  by_cases h : p ∣ q
  · rw [ite_eq_left h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
    intro hSquare
    exact (Nat.squarefree_iff_prime_squarefree.mp hSquare) p hp (mul_dvd_mul (dvd_refl p) h)
  · rw [ite_eq_right h,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.2 h),
      ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]

private def moebiusFlagCore (isPrime : ℕ → Bool) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0
    else if n = 1 then 1
    else if isPrime n then -1
    else
      let p := n.minFac
      let q := n / p
      if p ∣ q then 0 else -moebiusFlagCore isPrime fuel q

private theorem moebiusFlagCore_eq (isPrime : ℕ → Bool) (bound : ℕ)
    (hFlag : ∀ m ≤ bound, isPrime m = true → m.Prime) (fuel n : ℕ)
    (hnBound : n ≤ bound) (hfuel : n < 2 ^ fuel) : moebiusFlagCore isPrime fuel n = μ n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using hfuel
    subst n
    simp [moebiusFlagCore]
  | succ fuel ih =>
    by_cases h0 : n = 0
    · subst n
      simp [moebiusFlagCore]
    by_cases h1 : n = 1
    · subst n
      simp [moebiusFlagCore]
    by_cases hPr : isPrime n = true
    · simpa [moebiusFlagCore, h0, h1, hPr] using (ArithmeticFunction.moebius_apply_prime
        (hFlag n hnBound hPr)).symm
    let p := n.minFac
    let q := n / p
    have hp : p.Prime := Nat.minFac_prime h1
    have hProd : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hTwo : 2 * q ≤ n := (Nat.mul_le_mul_right q hp.two_le).trans hProd.le
    have hq : q ≤ bound := (Nat.div_le_self ..).trans hnBound
    have hNext : q < 2 ^ fuel := by
      rw [pow_succ] at hfuel
      omega
    simp only [moebiusFlagCore, ite_eq_right h0, ite_eq_right h1, ite_eq_right hPr]
    change (if p ∣ q then 0 else -moebiusFlagCore isPrime fuel q) = μ n
    rw [ih q hq hNext, ← moebius_prime_mul hp, hProd]

/-- Factor only composite inputs and stop as soon as the remaining quotient is a known prime. -/
def moebiusReplayWithPrimeFlag (isPrime : ℕ → Bool) (n : ℕ) : ℤ :=
  moebiusFlagCore isPrime (n.log2 + 1) n

theorem moebiusReplayWithPrimeFlag_eq (isPrime : ℕ → Bool) (bound n : ℕ)
    (hn : n ≤ bound) (hFlag : ∀ m ≤ bound, isPrime m = true → m.Prime) :
    moebiusReplayWithPrimeFlag isPrime n = μ n := by
  apply moebiusFlagCore_eq isPrime bound hFlag _ _ hn
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) n

end MertensPsiFactorial
