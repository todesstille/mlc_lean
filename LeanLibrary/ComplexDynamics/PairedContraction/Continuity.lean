module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem sum_continuous {P Q : Set ℂ} {H G : ℂ → ℂ}
    (h : ContinuousOn H Pᶜ) (g : ContinuousOn G Qᶜ) (a b : ℂ) :
    ContinuousOn (fun w => a * H w + b * G w) (P ∪ Q)ᶜ := by
  -- BEGIN PROOF
  have hP : (P ∪ Q)ᶜ ⊆ Pᶜ := compl_subset_compl.mpr subset_union_left
  have hQ : (P ∪ Q)ᶜ ⊆ Qᶜ := compl_subset_compl.mpr subset_union_right
  exact (continuousOn_const.mul (h.mono hP)).add (continuousOn_const.mul (g.mono hQ))
  -- END PROOF

end LeanLibrary.PairedContraction
