import MixedOrthogonality

namespace MixedCircle

/- The finite major-arc model theorem available in the repository has the
   hypotheses `4*10^18 ≤ n` and `30 ∣ n`.  The target range is
   `13*2^58 ≤ n ≤ 4*10^18`.  These hypotheses are incompatible: the only
   possible endpoint is `4*10^18`, which is not divisible by 3. -/

theorem target_range_upper_endpoint
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hlarge : 4000000000000000000 ≤ n) :
    n = 4000000000000000000 := by
  have hupper : n ≤ 4000000000000000000 := by
    simpa [C] using (Finset.mem_Icc.mp hn).2
  omega

theorem no_target_model_input :
    ¬ ∃ n : ℕ, n ∈ Finset.Icc L C ∧
      4000000000000000000 ≤ n ∧ 30 ∣ n := by
  rintro ⟨n, hn, hlarge, hdiv⟩
  have hend : n = 4000000000000000000 := target_range_upper_endpoint hn hlarge
  subst n
  norm_num at hdiv

theorem finite_major_fixed_model_vacuous_on_target
    {n : ℕ} (hn : n ∈ Finset.Icc L C) :
    ¬ (4000000000000000000 ≤ n ∧ 30 ∣ n) := by
  intro h
  exact no_target_model_input ⟨n, hn, h.1, h.2⟩

end MixedCircle

