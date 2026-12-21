module

public import LeanLibrary.ComplexDynamics.MarkedStraightening.Defs

public section

namespace LeanLibrary.MarkedStraightening

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.ExternalLimits
open LeanLibrary.QuadraticRigidity
open LeanLibrary.PositiveOrientation

theorem transition_filled {p : ℂ → ℂ} {K : Set ℂ} {c : ℂ} {F G : ℂ ≃ₜ ℂ}
    (hF : Straightens p K c F) (hG : Straightens p K c G) (w : ℂ) :
    transition F G w ∈ filled c ↔ w ∈ filled c := by
  -- BEGIN PROOF
  change G (F.symm w) ∈ filled c ↔ w ∈ filled c
  constructor
  · intro hw
    rw [← hG.filled_image] at hw
    obtain ⟨z, hz, heq⟩ := hw
    rw [G.injective heq] at hz
    rw [← hF.filled_image]
    exact ⟨F.symm w, hz, F.apply_symm_apply w⟩
  · intro hw
    rw [← hF.filled_image] at hw
    obtain ⟨z, hz, heq⟩ := hw
    rw [← hG.filled_image]
    exact ⟨z, hz, congrArg G (F.injective (heq.trans (F.apply_symm_apply w).symm))⟩
  -- END PROOF

end LeanLibrary.MarkedStraightening
