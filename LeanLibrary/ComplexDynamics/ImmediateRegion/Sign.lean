module

public import LeanLibrary.ComplexDynamics.ImmediateRegion.Defs

public section

namespace LeanLibrary.ImmediateRegion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion

theorem half_sign {R : ℝ} {G B : ℂ → ℂ} {c w z : ℂ} (hw : w ∈ halfDomain R)
    (hb : DifferentiableOn ℂ B (halfDomain R)) (he : ∀ t ∈ halfDomain R, quadraticMap c (B t) = G t)
    (hz : G w = quadraticMap c z) :
    ∃ H, DifferentiableOn ℂ H (halfDomain R) ∧ H w = z ∧
      ∀ t ∈ halfDomain R, quadraticMap c (H t) = G t := by
  -- BEGIN PROOF
  have hs := (he w hw).trans hz
  simp only [quadraticMap_def, add_left_inj] at hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hh | hh
  · exact ⟨B, hb, hh, he⟩
  · refine ⟨fun t => -B t, hb.neg, neg_eq_iff_eq_neg.mpr hh, ?_⟩
    intro t ht
    simpa only [quadraticMap_def, neg_sq] using he t ht
  -- END PROOF

end LeanLibrary.ImmediateRegion
