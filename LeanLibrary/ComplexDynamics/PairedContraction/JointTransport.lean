module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem joint_transport {c : ℂ} {P Q : Set ℂ} {D E : ℝ → ℝ → Set ℂ}
    (h : CutFamily c P D) (k : CutFamily c Q E) :
    ∃ K : ℝ, 0 < K ∧ ∀ R t L : ℝ, 0 < t → K ≤ L →
      quadraticMap c ⁻¹' closedBall 0 R ⊆ closedBall 0 R →
      IsCompact (quadraticMap c ⁻¹' jointCut D E R (t + L*t^2)) ∧
      quadraticMap c ⁻¹' jointCut D E R (t + L*t^2) ⊆ jointCut D E R t := by
  -- BEGIN PROOF
  obtain ⟨K₁, hK₁, hpull₁⟩ := h.pull
  obtain ⟨K₂, _, hpull₂⟩ := k.pull
  refine ⟨max K₁ K₂, hK₁.trans_le (le_max_left _ _), ?_⟩
  intro R t L ht hL hR
  obtain ⟨hcompact₁, hsub₁⟩ := hpull₁ R t L ht ((le_max_left _ _).trans hL) hR
  obtain ⟨hcompact₂, hsub₂⟩ := hpull₂ R t L ht ((le_max_right _ _).trans hL) hR
  exact ⟨hcompact₁.inter hcompact₂, inter_subset_inter hsub₁ hsub₂⟩
  -- END PROOF

end LeanLibrary.PairedContraction
