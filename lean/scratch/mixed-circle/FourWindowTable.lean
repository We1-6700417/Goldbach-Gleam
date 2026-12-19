import WheelInterval
import Mathlib.Data.Nat.Factors

namespace MixedCircle.Wheel.FourWindow

def small : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47]
def mid : List ℕ :=
  [599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503,
   499, 491,
   487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397,
   389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271,
   269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163,
   157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71,
   67, 61, 59, 53]

def base := 2 :: small
def moduli := mid ++ base

def tail (k : ℕ) : List ℕ :=
  (List.range k).filter fun p =>
    decide (600 ≤ p ∧ p.Coprime base.prod ∧ p.Coprime mid.prod)

def cost : List ℕ → ℕ
  | [] => 0
  | p::ps => 1000000 / p + 1 + cost ps

structure Cap where
  a : ℤ
  e : ℕ
  deriving DecidableEq

def Cap.merge (c b : Cap) (p : ℕ) : Cap :=
  ⟨c.a + ((2*b.a) / (p : ℤ) + 1), c.e + 2*b.e⟩

def hi : Cap := ⟨10000000,1⟩
def lo : Cap := ⟨-10000000,1⟩

structure Table where
  one : Cap
  two : Cap
  three : Cap

def grid : List ℕ → Table
  | [] => ⟨lo,hi,lo⟩
  | p::ps =>
    let t := grid ps
    ⟨t.one.merge hi p, t.two.merge t.one p, t.three.merge t.two p⟩

theorem small_ge : ∀ p ∈ small, 3 ≤ p := by decide +kernel

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def good : List ℕ → Bool
  | [] => true
  | p::ps => decide (p.Coprime ps.prod) && good ps

theorem good_cop {ps : List ℕ} (hg : good ps = true) : ps.Pairwise Nat.Coprime := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    exact List.pairwise_cons.mpr ⟨Nat.coprime_list_prod_right_iff.mp hg.1, ih hg.2⟩

theorem cop : moduli.Pairwise Nat.Coprime := good_cop (by decide +kernel)
theorem mid_ge : ∀ p ∈ mid, 1 < p := by decide +kernel
theorem moduli_lt : ∀ p ∈ moduli, p < 600 := by decide +kernel

theorem mid_spec : ((List.range 600).filter fun p =>
    decide (48 ≤ p ∧ p.Coprime base.prod)).reverse = mid := by decide +kernel

theorem cover_small (p : Fin 600) (hp : p.val.Prime) : p.val ∈ moduli := by
  by_cases h : p.val < 48
  · have hs : ∀ q : Fin 48, q.val.Prime → q.val ∈ base := by decide +kernel
    exact List.mem_append.mpr (.inr (hs ⟨p.val,h⟩ hp))
  have hb : ∀ q ∈ base, 0 < q ∧ q < 48 := by decide +kernel
  have hc : p.val.Coprime base.prod := by
    apply Nat.coprime_list_prod_right_iff.mpr
    intro q hq
    apply hp.coprime_iff_not_dvd.mpr
    exact fun hd => h ((Nat.le_of_dvd (hb q hq).1 hd).trans_lt (hb q hq).2)
  apply List.mem_append.mpr
  left
  rw [← mid_spec, List.mem_reverse, List.mem_filter]
  exact ⟨List.mem_range.mpr p.isLt,decide_eq_true ⟨le_of_not_gt h,hc⟩⟩

theorem base_value :
    (12751000000000000 : ℚ) ≤ 250000000000000000 * density 2 small ∧
    (25502000000000000 : ℚ) ≤ 250000000000000000 * density 6 small := by
  decide +kernel

theorem grid_value :
    (grid mid).two = ⟨4958424,17673⟩ ∧
    (grid mid).three = ⟨-3723264,1090025⟩ := by
  decide +kernel

theorem tail_spec {p k : ℕ} :
    p ∈ tail k ↔ p < k ∧ 600 ≤ p ∧ p.Coprime base.prod ∧ p.Coprime mid.prod := by
  simp only [tail,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem cover {p k : ℕ} (hp : p.Prime) (hk : p < k) :
    p ∈ tail k ∨ p ∈ moduli := by
  by_cases h : p < 600
  · exact Or.inr (cover_small ⟨p,h⟩ hp)
  have hc : ∀ q ∈ moduli, p.Coprime q := by
    intro q hq
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hpos : 0 < q := by
      rcases List.mem_append.mp hq with hq | hq
      · exact Nat.lt_trans (by decide) (mid_ge q hq)
      · rcases List.mem_cons.mp hq with rfl | hq
        · decide
        · exact Nat.lt_of_lt_of_le (by decide) (small_ge q hq)
    exact h ((Nat.le_of_dvd hpos hd).trans_lt (moduli_lt q hq))
  exact Or.inl (tail_spec.mpr ⟨hk,le_of_not_gt h,
    Nat.coprime_list_prod_right_iff.mpr (fun q hq => hc q (List.mem_append.mpr (.inr hq))),
    Nat.coprime_list_prod_right_iff.mpr (fun q hq => hc q (List.mem_append.mpr (.inl hq)))⟩)

#print axioms cover
#print axioms grid_value
end MixedCircle.Wheel.FourWindow
