import MixedOrthogonality
open MeasureTheory
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
namespace MixedCircle
noncomputable section

 theorem target_implies_mass_pos {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : (H : ℝ) / 4 ≤ coeff (arcs 105) n)
    (htarget : -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n) :
    0 < mass n := by
  have hsid := signed_identity (n := n) hn (by decide : 105 ≤ 1050)
  let x : ℝ := coeff (arcs 105) n
  let y : ℝ := coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n
  let m : ℝ := mass n
  change 0 < m
  have hsid' : y = m - x := by
    dsimp [x, y, m]
    exact hsid
  have hmajor' : (H : ℝ) / 4 ≤ x := by exact hmajor
  have htarget' : -(H : ℝ) / 4 < y := by exact htarget
  clear hsid hmajor htarget hn
  have hy : 0 < y + (H : ℝ) / 4 := by
    have hh := add_lt_add_right htarget' ((H : ℝ) / 4)
    convert hh using 1 <;> ring
  have hpos : 0 < (m - x) + (H : ℝ) / 4 := by
    rw [← hsid']
    exact hy
  have hx : 0 ≤ x - (H : ℝ) / 4 := sub_nonneg.mpr hmajor'
  generalize hz : (m - x) + (H : ℝ) / 4 = z at hpos
  generalize hw : x - (H : ℝ) / 4 = w at hx
  have hsum : 0 < z + w := add_pos_of_pos_of_nonneg hpos hx
  calc
    0 < z + w := hsum
    _ = m := by rw [← hz, ← hw]; ring

 theorem target_implies_pair {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : (H : ℝ) / 4 ≤ coeff (arcs 105) n)
    (htarget : -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n) :
    (pairs n).Nonempty := by
  have hsid := signed_identity (n := n) hn (by decide : 105 ≤ 1050)
  let x : ℝ := coeff (arcs 105) n
  let y : ℝ := coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n
  let m : ℝ := mass n
  have hsid' : y = m - x := by
    dsimp [x, y, m]
    exact hsid
  have hmajor' : (H : ℝ) / 4 ≤ x := by exact hmajor
  have htarget' : -(H : ℝ) / 4 < y := by exact htarget
  clear hsid hmajor htarget hn
  have hy : 0 < y + (H : ℝ) / 4 := by
    have hh := add_lt_add_right htarget' ((H : ℝ) / 4)
    convert hh using 1 <;> ring
  have hpos : 0 < (m - x) + (H : ℝ) / 4 := by
    rw [← hsid']
    exact hy
  have hx : 0 ≤ x - (H : ℝ) / 4 := sub_nonneg.mpr hmajor'
  generalize hz : (m - x) + (H : ℝ) / 4 = z at hpos
  generalize hw : x - (H : ℝ) / 4 = w at hx
  have hsum : 0 < z + w := add_pos_of_pos_of_nonneg hpos hx
  have hm : 0 < m := by
    calc
      0 < z + w := hsum
      _ = m := by rw [← hz, ← hw]; ring
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  have hz : mass n = 0 := by simp [mass, he]
  have hmz : m = 0 := by simpa [m] using hz
  rw [hmz] at hm
  exact (lt_irrefl 0 hm)

end
end MixedCircle

namespace MixedCircle
noncomputable section
 theorem target_implies_window_pair {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : (H : ℝ) / 4 ≤ coeff (arcs 105) n)
    (htarget : -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n) :
    ∃ p, p ∈ I ∧ p.Prime ∧ (n-p).Prime := by
  obtain ⟨p, hp⟩ := target_implies_pair hn hmajor htarget
  have hpI := (Finset.mem_filter.mp hp).1
  have hppair := (Finset.mem_filter.mp hp).2
  exact ⟨p, (Finset.mem_filter.mp hpI).1, (Finset.mem_filter.mp hpI).2,
    hppair⟩
end
end MixedCircle
