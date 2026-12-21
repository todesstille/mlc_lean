module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem joint_outer {c : ℂ} {P Q B : Set ℂ} {D E : ℝ → ℝ → Set ℂ} {R : ℝ}
    (h : CutFamily c P D) (k : CutFamily c Q E)
    (hb : IsCompact B) (ho : B ⊆ (P ∪ Q)ᶜ) (hi : B ⊆ closedBall 0 R) :
    ∀ᶠ s in 𝓝 (0 : ℝ), B ⊆ jointCut D E R s := by
  -- BEGIN PROOF
  have hP : B ⊆ Pᶜ := ho.trans (compl_subset_compl.mpr subset_union_left)
  have hQ : B ⊆ Qᶜ := ho.trans (compl_subset_compl.mpr subset_union_right)
  filter_upwards [h.outer R B hb hP hi, k.outer R B hb hQ hi] with s hD hE
  exact subset_inter hD hE
  -- END PROOF

end LeanLibrary.PairedContraction
