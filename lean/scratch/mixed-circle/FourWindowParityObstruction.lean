import IntersectionObstruction

open Finset
namespace MixedCircle

/-- The four-factor sieve count and the first-window prime count have
compatible marginals whose total is still smaller than the window size.
Consequently those two pointwise cardinality bounds alone are consistent
with an empty intersection. This is a finite parity obstruction, independent
of analytic estimates. -/
theorem four_window_marginals_allow_empty_intersection :
    ∃ U P R : Finset ℕ,
      U.card = 500000000000000000 ∧
      P ⊆ U ∧ R ⊆ U ∧
      9237000000000000 ≤ P.card ∧
      1221000000000000 ≤ R.card ∧
      (P ∩ R).card = 0 := by
  obtain ⟨P, R, hP, hR, hPc, hRc, hdisj⟩ :=
    MixedCircle.Thirty.disjoint_marginals
      (N := 500000000000000000)
      (a := 9237000000000000)
      (b := 1221000000000000)
      (by decide)
  refine ⟨Finset.range 500000000000000000, P, R, ?_, hP, hR, hPc, hRc, ?_⟩
  · simp
  · rw [Finset.card_eq_zero.mpr]
    exact Finset.eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      obtain ⟨hxP, hxR⟩ := Finset.mem_inter.mp hx
      exact (Finset.disjoint_left.mp hdisj) hxP hxR)

/-- In particular, replacing true prime pairs by a four-factor lower bound
cannot by itself establish any positive pointwise prime-pair count. -/
theorem four_window_count_does_not_imply_pair_floor :
    ∃ U P R : Finset ℕ,
      U.card = 500000000000000000 ∧
      P ⊆ U ∧ R ⊆ U ∧
      9237000000000000 ≤ P.card ∧
      1221000000000000 ≤ R.card ∧
      ¬ (0 < (P ∩ R).card) := by
  obtain ⟨U, P, R, hU, hP, hR, hPc, hRc, hzero⟩ :=
    four_window_marginals_allow_empty_intersection
  exact ⟨U, P, R, hU, hP, hR, hPc, hRc, by simpa [hzero]⟩

#print axioms four_window_marginals_allow_empty_intersection
#print axioms four_window_count_does_not_imply_pair_floor
end MixedCircle






