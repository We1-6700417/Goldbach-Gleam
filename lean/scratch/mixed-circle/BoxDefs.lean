import Mathlib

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
    simp only [arcs, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion]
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

theorem coeff_sdiff (U V : Set ℝ) (n : ℕ) (hV : MeasurableSet V)
    (hvu : V ⊆ U) (hu : U ⊆ unit) :
    coeff (U \ V) n = coeff U n - coeff V n := by
  have hc : Continuous (integrand n) := by unfold integrand S e; fun_prop
  have hi : IntegrableOn (integrand n) unit := hc.integrableOn_Icc
  unfold coeff
  rw [setIntegral_sdiff hV (hi.mono_set hu) hvu, Complex.sub_re]

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

end
end MixedCircle

