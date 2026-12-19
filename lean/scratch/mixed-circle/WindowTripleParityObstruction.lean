import FourWindowFinal
import IntersectionObstruction

namespace MixedCircle
open Finset

lemma generic_triple_marginals
    (a b c N : ℕ) (habc : a + b + c ≤ N) :
    ∃ U P Q R : Finset ℕ,
      U.card = N ∧ P ⊆ U ∧ Q ⊆ U ∧ R ⊆ U ∧
      P.card = a ∧ Q.card = b ∧ R.card = c ∧
      (P ∩ Q ∩ R).card = 0 := by
  let P : Finset ℕ := Finset.range a
  let Q : Finset ℕ := (Finset.range b).image (fun x => a + x)
  let R : Finset ℕ := (Finset.range c).image (fun x => a + b + x)
  let U : Finset ℕ := Finset.range N
  have haN : a ≤ N := by omega
  have hP : P ⊆ U := by
    intro x hx
    simp only [P, U, mem_range] at hx ⊢
    omega
  have hQ : Q ⊆ U := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only [U, mem_range] at hy ⊢
    omega
  have hR : R ⊆ U := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only [U, mem_range] at hy ⊢
    omega
  have hPc : P.card = a := by simp only [P, Finset.card_range]
  have hQc : Q.card = b := by
    unfold Q
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_range]
    · intro x y hxy
      exact Nat.add_left_cancel hxy
  have hRc : R.card = c := by
    unfold R
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_range]
    · intro x y hxy
      dsimp at hxy
      omega
  have hdPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hxQ
    simp only [P, mem_range] at hxP
    have hax : a ≤ x := by omega
    exact (Nat.not_lt_of_ge hax) hxP
  have hzero : (P ∩ Q ∩ R).card = 0 := by
    rw [Finset.card_eq_zero.mpr]
    exact Finset.eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      obtain ⟨hxPQ, hxR⟩ := Finset.mem_inter.mp hx
      obtain ⟨hxP, hxQ⟩ := Finset.mem_inter.mp hxPQ
      exact (Finset.disjoint_left.mp hdPQ) hxP hxQ)
  exact ⟨U, P, Q, R, by simp only [U, Finset.card_range], hP, hQ, hR,
    hPc, hQc, hRc, hzero⟩

 theorem window_triple_marginals_allow_empty_intersection :
    ∃ U P Q R : Finset ℕ,
      U.card = 500000000000000000 ∧
      P ⊆ U ∧ Q ⊆ U ∧ R ⊆ U ∧
      9237000000000000 ≤ P.card ∧
      200000000000000 ≤ Q.card ∧
      1221000000000000 ≤ R.card ∧
      (P ∩ Q ∩ R).card = 0 := by
  have h : 9237000000000000 + 200000000000000 + 1221000000000000 ≤
      500000000000000000 := by norm_num
  obtain ⟨U,P,Q,R,hU,hP,hQ,hR,hPc,hQc,hRc,hzero⟩ :=
    generic_triple_marginals 9237000000000000 200000000000000 1221000000000000
      500000000000000000 h
  refine ⟨U,P,Q,R,hU,hP,hQ,hR,?_,?_,?_,hzero⟩
  · simpa using hPc.ge
  · simpa using hQc.ge
  · simpa using hRc.ge

 theorem window_triple_marginals_do_not_imply_pair_floor :
    ∃ U P Q R : Finset ℕ,
      U.card = 500000000000000000 ∧
      P ⊆ U ∧ Q ⊆ U ∧ R ⊆ U ∧
      9237000000000000 ≤ P.card ∧
      200000000000000 ≤ Q.card ∧
      1221000000000000 ≤ R.card ∧
      ¬ (0 < (P ∩ Q ∩ R).card) := by
  obtain ⟨U,P,Q,R,hU,hP,hQ,hR,hPc,hQc,hRc,hzero⟩ :=
    window_triple_marginals_allow_empty_intersection
  exact ⟨U,P,Q,R,hU,hP,hQ,hR,hPc,hQc,hRc,by
    intro hpos
    rw [hzero] at hpos
    omega⟩

#print axioms generic_triple_marginals
#print axioms window_triple_marginals_allow_empty_intersection
#print axioms window_triple_marginals_do_not_imply_pair_floor
end MixedCircle

