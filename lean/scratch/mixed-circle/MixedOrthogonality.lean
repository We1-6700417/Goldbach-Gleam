import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/- Mixed-window Fourier identities and numerical pair-weight bounds.
   The projection onto integer frequencies follows the exp integral method
   of Conjectures.Goldbach.MixedCoefficient. Here the two finite windows are
   independent, and no range of size n is constructed. -/
open MeasureTheory
namespace MixedCircle
noncomputable section

def H : ℕ := 10^18
def L : ℕ := 13*2^58
def C : ℕ := 4*10^18
def I := Finset.Ioc (H/2) H
def J := Finset.Icc (L-H) (C-H/2-1)
def e (u : ℝ) := Complex.exp (((2*Real.pi*u : ℝ) : ℂ)*Complex.I)
def S (W : Finset ℕ) (t : ℝ) :=
  ∑ p ∈ W.filter Nat.Prime, (Real.log (p : ℝ) : ℂ)*e ((p : ℝ)*t)
def unit : Set ℝ := Set.Icc 0 1
def arcs (B : ℕ) := {t : ℝ | t ∈ unit ∧
    ∃ d ∈ Finset.Icc 1 B, ∃ a ∈ Finset.Icc 0 d, a.Coprime d ∧
      |t - (a : ℝ)/(d : ℝ)| ≤ (B : ℝ)/((d : ℝ)*(H : ℝ))}
def integrand (n : ℕ) (t : ℝ) := S I t * S J t * e (-(n : ℝ)*t)
def coeff (U : Set ℝ) (n : ℕ) := (∫ t in U, integrand n t).re
def pairs (n : ℕ) := (I.filter Nat.Prime).filter fun p => (n-p).Prime
def mass (n : ℕ) := ∑ p ∈ pairs n, Real.log (p : ℝ) * Real.log ((n-p : ℕ) : ℝ)

theorem arcs_measurable (B : ℕ) : MeasurableSet (arcs B) := by
  have h : arcs B = unit ∩ ⋃ d : ℕ, ⋃ a : ℕ,
      ({_t : ℝ | d ∈ Finset.Icc 1 B ∧ a ∈ Finset.Icc 0 d ∧ a.Coprime d} ∩
      {t : ℝ | |t - (a : ℝ)/(d : ℝ)| ≤ (B : ℝ)/((d : ℝ)*(H : ℝ))}) := by
    ext t
    simp only [arcs, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨ht, d, hd, a, ha, hcop, hnear⟩
      exact ⟨ht, d, a, ⟨hd, ha, hcop⟩, hnear⟩
    · rintro ⟨ht, d, a, ⟨hd, ha, hcop⟩, hnear⟩
      exact ⟨ht, d, hd, a, ha, hcop, hnear⟩
  rw [h]
  refine measurableSet_Icc.inter (MeasurableSet.iUnion fun d =>
    MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter ?_)
  exact measurableSet_le (by fun_prop) (by fun_prop)

theorem arcs_mono : Monotone arcs := by
  intro b B h t ht
  obtain ⟨hu, d, hd, a, ha, hcop, hx⟩ := ht
  obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
  exact ⟨hu, d, Finset.mem_Icc.mpr ⟨hd₁, hd₂.trans h⟩, a, ha, hcop,
    hx.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))⟩

theorem arcs_sub (B : ℕ) : arcs B ⊆ unit := fun _ ht => ht.1

theorem continuous_product (A B : Finset ℕ) (n : ℕ) :
    Continuous (fun t => S A t * S B t * e (-(n : ℝ)*t)) := by
  unfold S e
  fun_prop

theorem coeff_sdiff (U V : Set ℝ) (n : ℕ) (hV : MeasurableSet V)
    (hvu : V ⊆ U) (hu : U ⊆ unit) :
    coeff (U \ V) n = coeff U n - coeff V n := by
  have hc : Continuous (integrand n) := continuous_product I J n
  have hi : IntegrableOn (integrand n) unit := hc.integrableOn_Icc
  unfold coeff
  rw [setIntegral_sdiff hV (hi.mono_set hu) hvu, Complex.sub_re]

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_integral (m : ℤ) :
    (∫ t in (0 : ℝ)..1, e ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm, e]
  let w := (m : ℂ) * (2 * Real.pi * Complex.I)
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hw : w ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm)
    (mul_ne_zero (mul_ne_zero two_ne_zero hp) Complex.I_ne_zero)
  have f (t : ℝ) : e ((m : ℝ) * t) = Complex.exp (w * (t : ℂ)) := by
    unfold e w
    push_cast
    congr 1
    ring
  have hω : Complex.exp w = 1 := Complex.exp_int_mul_two_pi_mul_I m
  simp_rw [f]
  rw [integral_exp_mul_complex hw]
  simp [hm, hω]

theorem mixed_projection (A B : Finset ℕ) (n : ℕ)
    (ha : ∀ p ∈ A, p ≤ n) :
    (∫ t in unit, S A t * S B t * e (-(n : ℝ)*t)) =
      ((∑ p ∈ (A.filter Nat.Prime).filter (fun p => n-p ∈ B.filter Nat.Prime),
        Real.log (p : ℝ) * Real.log ((n-p : ℕ) : ℝ) : ℝ) : ℂ) := by
  let f (p q : ℕ) (t : ℝ) :=
    ((Real.log (p : ℝ) : ℂ) * Real.log (q : ℝ)) *
      e ((((p : ℤ) + q - n : ℤ) : ℝ) * t)
  have hc (p q : ℕ) : Continuous (f p q) := by unfold f e; fun_prop
  have hexp (t : ℝ) : S A t * S B t * e (-(n : ℝ)*t) =
      ∑ p ∈ A.filter Nat.Prime, ∑ q ∈ B.filter Nat.Prime, f p q t := by
    unfold S
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hs : ((((p : ℤ) + q - n : ℤ) : ℝ) * t) =
        (p : ℝ)*t + (q : ℝ)*t + -(n : ℝ)*t := by push_cast; ring
    unfold f
    rw [hs, e_add, e_add]
    ring
  unfold unit
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun p _ =>
      (continuous_finsetSum _ (fun q _ => hc p q)).intervalIntegrable 0 1)]
  conv_rhs => rw [Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := ha p (Finset.mem_filter.mp hp).1
  have hf (q : ℕ) : (p : ℤ) + q - n = 0 ↔ q = n-p := by omega
  rw [intervalIntegral.integral_finsetSum (fun q _ => (hc p q).intervalIntegrable 0 1)]
  simp only [f, intervalIntegral.integral_const_mul, phase_integral, hf,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split <;> simp only [Complex.ofReal_mul, Complex.ofReal_zero]

theorem reflection {n p : ℕ} (hn : n ∈ Finset.Icc L C) (hp : p ∈ I) :
    p ≤ n ∧ n-p ∈ J := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_Ioc.mp hp
  unfold J
  rw [Finset.mem_Icc]
  dsimp only [L, H, C] at *
  omega

theorem full_eq_mass {n : ℕ} (hn : n ∈ Finset.Icc L C) :
    coeff unit n = mass n := by
  have heq : (I.filter Nat.Prime).filter (fun p => n-p ∈ J.filter Nat.Prime) =
      pairs n := by
    apply Finset.filter_congr
    intro p hp
    rw [Finset.mem_filter, and_iff_right (reflection hn (Finset.mem_filter.mp hp).1).2]
  unfold coeff integrand
  rw [mixed_projection I J n (fun _ hp => (reflection hn hp).1), heq, Complex.ofReal_re]
  rfl

theorem signed_identity {n : ℕ} (hn : n ∈ Finset.Icc L C) {b B : ℕ} (h : b ≤ B) :
    coeff (arcs B \ arcs b) n + coeff (unit \ arcs B) n = mass n - coeff (arcs b) n := by
  rw [coeff_sdiff _ _ n (arcs_measurable b) (arcs_mono h) (arcs_sub B),
    coeff_sdiff _ _ n (arcs_measurable B) (arcs_sub B) (Set.Subset.refl _),
    full_eq_mass hn]
  ring

theorem signed_iff {n : ℕ} (hn : n ∈ Finset.Icc L C) :
    (-(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n) ↔
      coeff (arcs 105) n - (H : ℝ) / 4 < mass n := by
  rw [signed_identity hn (by decide : 105 ≤ 1050)]
  exact (show ∀ x a m : ℝ, -x / 4 < m - a ↔ a - x / 4 < m from
    fun x a m => by constructor <;> intro h <;> linarith) _ _ _

/- For any admissible pair, p+q is fixed and p ≤ q. The product of
   logarithms increases when the two arguments move towards each other. -/
theorem product_transfer {x u y v : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hxv : x ≤ v) (hsum : x+u ≤ y+v) : x*u ≤ y*v := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxv),
    mul_le_mul_of_nonneg_left hsum hx]

theorem log_transfer {x u y v : ℝ} (hx : 1 ≤ x) (hu : 0 < u)
    (hxy : x ≤ y) (hxv : x ≤ v) (hsum : x+u ≤ y+v) :
    Real.log x * Real.log u ≤ Real.log y * Real.log v := by
  have hx' : 0 < x := by linarith
  have hy : 0 < y := hx'.trans_le hxy
  have hv : 0 < v := hx'.trans_le hxv
  apply product_transfer (Real.log_nonneg hx) (Real.log_le_log hx' hxy) (Real.log_le_log hx' hxv)
  rw [← Real.log_mul hx'.ne' hu.ne', ← Real.log_mul hy.ne' hv.ne']
  exact Real.log_le_log (mul_pos hx' hu) (product_transfer hx'.le hxy hxv hsum)

theorem pair_weight_range {n p : ℕ} (hn : n ∈ Finset.Icc L C) (hp : p ∈ I) :
    Real.log 500000000000000000 * Real.log 3246994889972252672 ≤
      Real.log (p : ℝ) * Real.log ((n-p : ℕ) : ℝ) ∧
    Real.log (p : ℝ) * Real.log ((n-p : ℕ) : ℝ) ≤
      Real.log 1000000000000000000 * Real.log 3000000000000000000 := by
  obtain ⟨hl, hc⟩ := Finset.mem_Icc.mp hn
  obtain ⟨hp₀, hp₁⟩ := Finset.mem_Ioc.mp hp
  dsimp only [L, C, H] at hl hc hp₀ hp₁
  constructor
  · apply log_transfer (by norm_num) (by norm_num)
    all_goals norm_cast; omega
  · apply log_transfer
    all_goals norm_cast
    all_goals omega

private def taylor (r : ℝ) := ∑ i ∈ Finset.range 8, r^i / (Nat.factorial i : ℝ)

private theorem taylor_le {r : ℝ} (hr : 0 ≤ r) : taylor r ≤ Real.exp r :=
  Real.sum_le_exp_of_nonneg hr 8

private theorem exp_nat (k : ℕ) : Real.exp (k : ℝ) = (Real.exp 1)^k := by
  rw [← Real.exp_nat_mul, mul_one]

private theorem cert_lower (k : ℕ) (r x : ℝ) (hr : 0 ≤ r) (hx : 0 < x)
    (h : (2.71828183 : ℝ)^k < x * taylor r) :
    (k : ℝ) - r < Real.log x := by
  rw [← Real.exp_lt_exp, Real.exp_log hx, Real.exp_sub, div_lt_iff₀ (Real.exp_pos _), exp_nat]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (2.71828183 : ℝ)) k)
    (h.trans_le (mul_le_mul_of_nonneg_left (taylor_le hr) hx.le))

private theorem cert_upper (k : ℕ) (r x : ℝ) (hr : 0 ≤ r) (hx : 0 < x)
    (h : x < (2.71828182 : ℝ)^k * taylor r) :
    Real.log x < (k : ℝ) + r := by
  rw [← Real.exp_lt_exp, Real.exp_log hx, Real.exp_add, exp_nat]
  apply h.trans_le
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k)
    (taylor_le hr) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

theorem min_pair_bound :
    (1737.08 : ℝ) < Real.log 500000000000000000 * Real.log 3246994889972252672 := by
  have h₁ := cert_lower 41 0.24662 500000000000000000 (by norm_num) (by norm_num)
    (by norm_num [taylor, Finset.sum_range_succ, Nat.factorial])
  have h₂ := cert_lower 43 0.37574 3246994889972252672 (by norm_num) (by norm_num)
    (by norm_num [taylor, Finset.sum_range_succ, Nat.factorial])
  norm_num at h₁ h₂
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul h₁.le h₂.le (by norm_num) (by linarith))

theorem max_pair_bound :
    Real.log 1000000000000000000 * Real.log 3000000000000000000 < (1763.35 : ℝ) := by
  have h₁ := cert_upper 41 0.44654 1000000000000000000 (by norm_num) (by norm_num)
    (by norm_num [taylor, Finset.sum_range_succ, Nat.factorial])
  have h₂ := cert_upper 42 0.54515 3000000000000000000 (by norm_num) (by norm_num)
    (by norm_num [taylor, Finset.sum_range_succ, Nat.factorial])
  norm_num at h₁ h₂
  exact lt_of_le_of_lt (mul_le_mul h₁.le h₂.le (Real.log_nonneg (by norm_num)) (by norm_num))
    (by norm_num)

theorem pair_weight_bounds {n p : ℕ} (hn : n ∈ Finset.Icc L C) (hp : p ∈ I) :
    (1737.08 : ℝ) < Real.log (p : ℝ) * Real.log ((n-p : ℕ) : ℝ) ∧
      Real.log (p : ℝ) * Real.log ((n-p : ℕ) : ℝ) < 1763.35 := by
  have h := pair_weight_range hn hp
  exact ⟨min_pair_bound.trans_le h.1, h.2.trans_lt max_pair_bound⟩

theorem count_bounds {n : ℕ} (hn : n ∈ Finset.Icc L C) :
    1737.08 * ((pairs n).card : ℝ) ≤ mass n ∧
      mass n ≤ 1763.35 * ((pairs n).card : ℝ) := by
  have hc (r : ℝ) : r * ((pairs n).card : ℝ) = ∑ _ ∈ pairs n, r := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hc, hc, mass]
  constructor
  · exact Finset.sum_le_sum fun p hp =>
      (pair_weight_bounds hn (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.le
  · exact Finset.sum_le_sum fun p hp =>
      (pair_weight_bounds hn (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.le

private theorem thresholds {P : Prop} {a m c : ℝ} (h : P ↔ a < m)
    (hc : 1737.08 * c ≤ m ∧ m ≤ 1763.35 * c) :
    (a < 1737.08 * c → P) ∧ (P → a < 1763.35 * c) :=
  ⟨fun hx => h.mpr (hx.trans_le hc.1), fun hx => (h.mp hx).trans_le hc.2⟩

theorem count_thresholds {n : ℕ} (hn : n ∈ Finset.Icc L C) :
    (coeff (arcs 105) n - (H : ℝ)/4 < 1737.08 * ((pairs n).card : ℝ) →
      -(H : ℝ)/4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n) ∧
    (-(H : ℝ)/4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n →
      coeff (arcs 105) n - (H : ℝ)/4 < 1763.35 * ((pairs n).card : ℝ)) := by
  exact thresholds (signed_iff hn) (count_bounds hn)

end
end MixedCircle
