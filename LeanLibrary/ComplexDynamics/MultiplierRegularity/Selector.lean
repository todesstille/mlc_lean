module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem half_properties (c : ℂ) (S : Set ℂ) :
    MeasurableSet half ∧ InjOn (quadraticMap c) half ∧
    quadraticMap c '' ((quadraticMap c ⁻¹' S) ∩ half) = S ∧
    ((quadraticMap c ⁻¹' S) ∩ half) ∪ -((quadraticMap c ⁻¹' S) ∩ half) =
      quadraticMap c ⁻¹' S ∧
    ((quadraticMap c ⁻¹' S) ∩ half) ∩ -((quadraticMap c ⁻¹' S) ∩ half) ⊆ {0} := by
  -- BEGIN PROOF
  have hchoose (w : ℂ) : w ∈ half ∨ -w ∈ half := by
    change (0 < w.re ∨ w.re = 0 ∧ 0 ≤ w.im) ∨ (0 < (-w).re ∨ (-w).re = 0 ∧ 0 ≤ (-w).im)
    rw [neg_re, neg_im]
    rcases lt_trichotomy w.re 0 with hneg | hzero | hpos
    · exact Or.inr (Or.inl (neg_pos.mpr hneg))
    · rcases le_total 0 w.im with him | him
      · exact Or.inl (Or.inr ⟨hzero, him⟩)
      · exact Or.inr (Or.inr ⟨by rw [hzero, neg_zero], neg_nonneg.mpr him⟩)
    · exact Or.inl (Or.inl hpos)
  have hzero (w : ℂ) (hw : w ∈ half) (hnw : -w ∈ half) : w = 0 := by
    change 0 < w.re ∨ w.re = 0 ∧ 0 ≤ w.im at hw
    change 0 < (-w).re ∨ (-w).re = 0 ∧ 0 ≤ (-w).im at hnw
    simp only [neg_re, neg_im] at hnw
    rcases hw with hre | ⟨hre, him⟩ <;> rcases hnw with hnre | ⟨hnre, hnim⟩
    all_goals apply Complex.ext <;> simp only [zero_re, zero_im] <;> linarith
  have hneg (z : ℂ) : quadraticMap c (-z) = quadraticMap c z := by
    simp [quadraticMap_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change MeasurableSet ({w : ℂ | 0 < w.re} ∪ ({w : ℂ | w.re = 0} ∩ {w : ℂ | 0 ≤ w.im}))
    exact (measurableSet_lt measurable_const continuous_re.measurable).union
      ((measurableSet_eq_fun continuous_re.measurable measurable_const).inter
        (measurableSet_le measurable_const continuous_im.measurable))
  · intro z hz w hw heq
    have hsq : z ^ 2 = w ^ 2 := by simpa only [quadraticMap_def, add_left_inj] using heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hzw | hzw
    · exact hzw
    · have hw0 := hzero w hw (hzw ▸ hz)
      simpa only [hw0, neg_zero] using hzw
  · apply Set.Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩
      exact hz.1
    · intro y hy
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y - c) (n := 2) (by norm_num)
      have hzq : quadraticMap c z = y := by rw [quadraticMap_def, hz, sub_add_cancel]
      rcases hchoose z with hh | hh
      · exact ⟨z, ⟨show quadraticMap c z ∈ S from hzq.symm ▸ hy, hh⟩, hzq⟩
      · have hnzq := (hneg z).trans hzq
        exact ⟨-z, ⟨show quadraticMap c (-z) ∈ S from hnzq.symm ▸ hy, hh⟩, hnzq⟩
  · ext z
    constructor
    · rintro (hz | hz)
      · exact hz.1
      · change quadraticMap c z ∈ S
        rw [← hneg z]
        exact (Set.mem_neg.mp hz).1
    · intro hz
      rcases hchoose z with hh | hh
      · exact Or.inl ⟨hz, hh⟩
      · refine Or.inr (Set.mem_neg.mpr ⟨?_, hh⟩)
        change quadraticMap c (-z) ∈ S
        rw [hneg]
        exact hz
  · intro z hz
    exact Set.mem_singleton_iff.mpr (hzero z hz.1.2 (Set.mem_neg.mp hz.2).2)
  -- END PROOF

end LeanLibrary.MultiplierRegularity
