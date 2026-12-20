import MixedOrthogonality

namespace MixedCircle

/-!
The adaptive cutoff used by the official finite-major modules is
Q n = (Nat.log 2 (n+2))^2.  On the frozen target range it is already at
least 61^2, far above the fixed denominator cutoff 105 in `arcs 105`.
This is an arithmetic interface certificate only.  It does not assert an
inclusion between the two arc definitions, whose widths also differ.
-/

def adaptiveQ (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

theorem adaptiveQ_at_L : adaptiveQ L = 3721 := by
  decide

theorem adaptiveQ_ge_3721 {n : ℕ} (hn : L ≤ n) :
    3721 ≤ adaptiveQ n := by
  have harg : L + 2 ≤ n + 2 := Nat.add_le_add_right hn 2
  have hlog : Nat.log 2 (L + 2) ≤ Nat.log 2 (n + 2) :=
    Nat.log_mono_right harg
  have hLlog : Nat.log 2 (L + 2) = 61 := by
    decide
  have hlog' : 61 ≤ Nat.log 2 (n + 2) := by
    simpa [hLlog] using hlog
  have hsq : 61 ^ 2 ≤ (Nat.log 2 (n + 2)) ^ 2 :=
    Nat.pow_le_pow_left hlog' 2
  simpa [adaptiveQ] using hsq

theorem adaptiveQ_gt_105 {n : ℕ} (hn : L ≤ n) :
    105 < adaptiveQ n := by
  have hq := adaptiveQ_ge_3721 hn
  norm_num at hq ⊢
  exact lt_of_lt_of_le (by decide : 105 < 3721) hq

end MixedCircle
#print axioms MixedCircle.adaptiveQ_ge_3721


