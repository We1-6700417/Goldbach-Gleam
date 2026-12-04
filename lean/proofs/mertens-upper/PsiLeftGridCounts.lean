import PsiLeftGrid
import Mathlib.Analysis.Complex.ExponentialBounds

namespace MertensPsiLeftGrid

open Finset

def gridPoint (k : ℕ) : ℕ := 1000000000000 + 4000000 * k

def primeCount (a b : ℕ) : ℕ := ((Ioc a b).filter Nat.Prime).card

private def rowWeight (k count : ℕ) : ℕ := count * (27631032 + 4 * k)

private def mass (start : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => rowWeight (start + 1) c + mass (start + 1) cs

private def budget (k : ℕ) : ℕ := 1000000 * (4000000 * k + 1616000)

def checkCounts (start past : ℕ) : List ℕ → Bool
  | [] => true
  | c :: cs =>
    let next := past + rowWeight (start + 1) c
    (next ≤ budget (start + 1)) && checkCounts (start + 1) next cs

def countsCover (start : ℕ) : List ℕ → Prop
  | [] => True
  | c :: cs => primeCount (gridPoint start) (gridPoint (start + 1)) ≤ c ∧
    countsCover (start + 1) cs

private theorem checkCounts_take {cs : List ℕ} {start past k : ℕ}
    (hStart : past ≤ budget start) (hCheck : checkCounts start past cs = true)
    (hk : k ≤ cs.length) : past + mass start (cs.take k) ≤ budget (start + k) := by
  induction cs generalizing start past k with
  | nil =>
    have : k = 0 := by simpa using hk
    simpa [this, mass] using hStart
  | cons c cs ih =>
    cases k with
    | zero => simpa [mass] using hStart
    | succ k =>
      simp only [checkCounts, Bool.and_eq_true, decide_eq_true_eq] at hCheck
      have hNext := ih hCheck.1 hCheck.2 (by simpa using hk)
      simpa [mass, Nat.add_assoc, Nat.add_comm 1 k] using hNext

private theorem countsCover_take {cs : List ℕ} {start k : ℕ} (h : countsCover start cs) :
    countsCover start (cs.take k) := by
  induction cs generalizing start k with
  | nil => simp [countsCover]
  | cons c cs ih =>
    cases k with
    | zero => trivial
    | succ k => exact ⟨h.1, ih h.2⟩

theorem log_gridPoint_le (k : ℕ) :
    Real.log (gridPoint k : ℝ) ≤ (27631032 + 4 * (k : ℝ)) / 1000000 := by
  have hPos : 0 < (gridPoint k : ℝ) := by unfold gridPoint; positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hPos (by norm_num : (0 : ℝ) < 1000000000000))
  rw [Real.log_div hPos.ne' (by norm_num)] at h
  have hA : Real.log (1000000000000 : ℝ) ≤ 27.631032 := by
    rw [show (1000000000000 : ℝ) = 10 ^ (12 : ℕ) by norm_num, Real.log_pow, Real.log_ten_eq]
    linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]
  simp only [gridPoint, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h ⊢
  linarith only [h, hA]

theorem theta_sub_le_primeCount_mul_log {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) ≤ primeCount a b * Real.log b := by
  simp only [Chebyshev.theta, Nat.floor_natCast, sum_filter, sub_le_iff_le_add]
  rw [← sum_Ioc_consecutive (f := fun p : ℕ => if p.Prime then Real.log p else 0)
      (Nat.zero_le a) hab]
  have hEach : (∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log p) ≤
      (∑ _p ∈ (Ioc a b).filter Nat.Prime, Real.log b) := by
    apply sum_le_sum
    intro p hp
    obtain ⟨⟨_, hpb⟩, hpPrime⟩ := by simpa only [mem_filter, mem_Ioc] using hp
    exact Real.log_le_log (by exact_mod_cast hpPrime.pos) (by exact_mod_cast hpb)
  simpa [primeCount, sum_filter, add_comm, add_left_comm, add_assoc] using
    add_le_add_left hEach (∑ p ∈ Ioc 0 a, if p.Prime then Real.log p else 0)

private theorem theta_sub_grid_le {start : ℕ} {cs : List ℕ} (h : countsCover start cs) :
    Chebyshev.theta (gridPoint (start + cs.length) : ℝ) - Chebyshev.theta (gridPoint start : ℝ) ≤
      (mass start cs : ℝ) / 1000000 := by
  induction cs generalizing start with
  | nil => simp [mass]
  | cons c cs ih =>
    have hab : gridPoint start ≤ gridPoint (start + 1) := by unfold gridPoint; omega
    have hb : 1 ≤ gridPoint (start + 1) := by unfold gridPoint; omega
    have hLog := log_gridPoint_le (start + 1)
    have hc : (primeCount (gridPoint start) (gridPoint (start + 1)) : ℝ) ≤ c :=
      by exact_mod_cast h.1
    have hLogNonneg : 0 ≤ Real.log (gridPoint (start + 1) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hb)
    have hStep := (theta_sub_le_primeCount_mul_log hab).trans
      (mul_le_mul hc hLog hLogNonneg (Nat.cast_nonneg c))
    have hRest := ih h.2
    simp only [List.length_cons, mass, rowWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [show start + (cs.length + 1) = start + 1 + cs.length by omega]
    push_cast at hStep
    linarith only [hStep, hRest]

/-- Integer checks and actual prime-count bounds give a complete analytic
interpolation once the starting value and prime-power correction are certified. -/
theorem left_slab_of_counts_with_offset {cs : List ℕ} {past : ℕ} (hlen : cs.length = 2500)
    (hStart : past ≤ 1616000000000)
    (hCheck : checkCounts 0 past cs = true) (hCounts : countsCover 0 cs)
    (hAnchor : Chebyshev.psi (gridPoint 0 : ℝ) - (gridPoint 0 : ℝ) ≤
      53000 + (past : ℝ) / 1000000)
    (hPowers : ∀ k : ℕ, k ≤ 2500 →
      (Chebyshev.psi (gridPoint k : ℝ) - Chebyshev.theta (gridPoint k : ℝ)) -
        (Chebyshev.psi (gridPoint 0 : ℝ) - Chebyshev.theta (gridPoint 0 : ℝ)) ≤ 43150)
    {x : ℝ} (hlo : 1000000000000 ≤ x) (hhi : x ≤ 1010000000000) :
    Chebyshev.psi x - x ≤ 6836e-9 * x - 1.12 * Real.sqrt x := by
  apply left_slab_of_grid ?_ hlo hhi
  intro k hk
  have hk' : k ≤ cs.length := hlen.symm ▸ hk
  have hStart' : past ≤ budget 0 := by simpa [budget] using hStart
  have hMass := checkCounts_take hStart' hCheck hk'
  simp only [Nat.zero_add] at hMass
  have hMassReal : (past : ℝ) + (mass 0 (cs.take k) : ℝ) ≤ (budget k : ℝ) := by exact_mod_cast hMass
  have hTheta := theta_sub_grid_le (countsCover_take (k := k) hCounts)
  simp only [List.length_take, min_eq_left hk', Nat.zero_add] at hTheta
  have hPow := hPowers k hk
  simp only [gridPoint, budget, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    mul_zero, add_zero] at hAnchor hMassReal hTheta hPow
  linarith only [hAnchor, hMassReal, hTheta, hPow]

theorem left_slab_of_counts {cs : List ℕ} (hlen : cs.length = 2500)
    (hCheck : checkCounts 0 0 cs = true) (hCounts : countsCover 0 cs)
    (hAnchor : Chebyshev.psi (gridPoint 0 : ℝ) - (gridPoint 0 : ℝ) ≤ 53000)
    (hPowers : ∀ k : ℕ, k ≤ 2500 →
      (Chebyshev.psi (gridPoint k : ℝ) - Chebyshev.theta (gridPoint k : ℝ)) -
        (Chebyshev.psi (gridPoint 0 : ℝ) - Chebyshev.theta (gridPoint 0 : ℝ)) ≤ 43150)
    {x : ℝ} (hlo : 1000000000000 ≤ x) (hhi : x ≤ 1010000000000) :
    Chebyshev.psi x - x ≤ 6836e-9 * x - 1.12 * Real.sqrt x :=
  left_slab_of_counts_with_offset hlen (Nat.zero_le _) hCheck hCounts (by simpa using hAnchor)
    hPowers hlo hhi

end MertensPsiLeftGrid
