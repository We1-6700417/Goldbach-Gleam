import MixedOrthogonality
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial

/- Quantitative form of the central-binomial argument in Mathlib.NumberTheory.Bertrand.
   The low-prime estimate below follows its centralBinom_le_of_no_bertrand_prime.
   Original authors Patrick Stevens and Bolton Bailey, Apache 2.0. -/

namespace MixedCircle
open Nat

private theorem central_window_bound (n : ℕ) (hn : 4 ≤ n) :
    n.centralBinom ≤ (2 * n) ^ (sqrt (2 * n) + ((Finset.Ioc n (2 * n)).filter Nat.Prime).card)
      * 4 ^ (2 * n / 3) := by
  let S := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  let T := (Finset.Ioc n (2 * n)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hn2 : 1 ≤ 2 * n := by omega
  have hfactor : ∀ p : ℕ, f p ≤ 2 * n := fun _ => pow_factorization_choose_le hn2
  have hdisj : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hpt
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpt).1).1
    omega
  have hidentity : (∏ p ∈ S ∪ T, f p) = n.centralBinom := by
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    apply Finset.prod_subset
    · intro p hp
      simp only [Finset.mem_range]
      rcases Finset.mem_union.mp hp with hp | hp
      · have h := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
        omega
      · have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
        omega
    · intro p hp hout
      have h2 := Finset.mem_range.mp hp
      unfold f
      by_cases h : p.Prime
      · have hs : 2 * n / 3 < p := by
          by_contra! hle
          exact hout (Finset.mem_union.mpr (.inl
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)))
        have ht : p ≤ n := by
          by_contra! hgt
          exact hout (Finset.mem_union.mpr (.inr
            (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, by omega⟩, h⟩)))
        rw [factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) ht (by omega),
          Nat.pow_zero]
      · rw [factorization_eq_zero_of_not_prime _ h, Nat.pow_zero]
  have hlo : (∏ p ∈ S, f p) ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod fun p _ => hfactor p).trans ?_
      rw [Finset.prod_const]
      apply Nat.pow_le_pow_right hn2
      have hc : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine (Finset.card_le_card ?_).trans hc.le
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (Finset.mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.mp h2)
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
  have hhi : (∏ p ∈ T, f p) ≤ (2 * n) ^ T.card := by
    exact (Finset.prod_le_prod fun p _ => hfactor p).trans (Finset.prod_const _).le
  rw [← hidentity, Finset.prod_union hdisj, pow_add, mul_right_comm]
  exact Nat.mul_le_mul hlo hhi

private theorem prime_count_exponent (n k : ℕ) (hn : 4 ≤ n) (hk : 2 * n ≤ 4 ^ k) :
    n < k * (1 + (sqrt (2 * n) + ((Finset.Ioc n (2 * n)).filter Nat.Prime).card))
      + 2 * n / 3 := by
  let d := sqrt (2 * n) + ((Finset.Ioc n (2 * n)).filter Nat.Prime).card
  have h : 4 ^ n < 4 ^ (k * (1 + d) + 2 * n / 3) := by
    apply (Nat.four_pow_lt_mul_centralBinom n hn).trans_le
    rw [pow_add, pow_mul, pow_add, pow_one, mul_assoc]
    apply Nat.mul_le_mul (by omega)
    apply (central_window_bound n hn).trans
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hk d) le_rfl
  by_contra! hle
  exact (not_le_of_gt h) (Nat.pow_le_pow_right (by decide) hle)

theorem first_window_prime_floor :
    5555554555555555 ≤ (I.filter Nat.Prime).card := by
  have aux (c s : ℕ) (hs : s ≤ 1000000000)
      (ha : 500000000000000000 < 30 * (1 + (s + c)) + 2 * 500000000000000000 / 3) :
      5555554555555555 ≤ c := by omega
  have h := prime_count_exponent 500000000000000000 30 (by decide) (by decide)
  have hs : Nat.sqrt (2 * 500000000000000000) ≤ 1000000000 := by
    exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))
  have hI : I = Finset.Ioc (500000000000000000 : ℕ) (2 * 500000000000000000) :=
    congrArg₂ (fun a b : ℕ => Finset.Ioc a b)
      (show H / 2 = 500000000000000000 by unfold H; decide)
      (show H = 2 * 500000000000000000 by unfold H; decide)
  rw [hI]
  exact aux _ _ hs h

/-- At least 2.6 percent or 5 percent, respectively, of actual first-window
primes having a prime complement would suffice for the two count budgets. -/
theorem pair_proportions (n : ℕ) :
    (13 * (I.filter Nat.Prime).card ≤ 500 * (pairs n).card →
      143920000000000 ≤ (pairs n).card) ∧
    ((I.filter Nat.Prime).card ≤ 20 * (pairs n).card →
      277000000000000 ≤ (pairs n).card) := by
  have aux (a b : ℕ) (ha : 5555554555555555 ≤ a) :
      (13 * a ≤ 500 * b → 143920000000000 ≤ b) ∧
      (a ≤ 20 * b → 277000000000000 ≤ b) := by omega
  exact aux _ _ first_window_prime_floor

/-- Count distinct prime anchors even if the reflected number is composite. -/
def compositeAnchors (n : ℕ) : Finset ℕ :=
  (I.filter Nat.Prime).filter fun p => ¬ (n - p).Prime

theorem compositeAnchors_spec {n p : ℕ} (hn : n ∈ Finset.Icc L C)
    (hp : p ∈ compositeAnchors n) :
    p ∈ I ∧ p.Prime ∧ n - p ∈ J ∧ 1 < n - p ∧ ¬ (n - p).Prime := by
  obtain ⟨hpi, hnp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp hpi
  have hj := (reflection hn hi).2
  have hlo := (Finset.mem_Icc.mp hj).1
  exact ⟨hi, hpr, hj, lt_of_lt_of_le (by unfold L H; decide) hlo, hnp⟩

theorem composite_floor_if_count_fails {n : ℕ} (hf : (pairs n).card < 143920000000000) :
    5411634555555556 ≤ (compositeAnchors n).card ∧
      487 * (I.filter Nat.Prime).card < 500 * (compositeAnchors n).card := by
  have split : (pairs n).card + (compositeAnchors n).card = (I.filter Nat.Prime).card :=
    Finset.card_filter_add_card_filter_not (s := I.filter Nat.Prime) (fun p => (n - p).Prime)
  have aux (a b c : ℕ) (ha : 5555554555555555 ≤ a) (hb : b < 143920000000000)
      (he : b + c = a) : 5411634555555556 ≤ c ∧ 487 * a < 500 * c := by omega
  exact aux _ _ _ first_window_prime_floor hf split

#print axioms first_window_prime_floor
#print axioms pair_proportions
#print axioms compositeAnchors_spec
#print axioms composite_floor_if_count_fails

end MixedCircle
