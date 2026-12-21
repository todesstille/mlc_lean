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

theorem transition_commutes {p : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {F G : ℂ ≃ₜ ℂ}
    (he : ∀ z ∈ U, F (p z) = quadraticMap c (F z) ∧ G (p z) = quadraticMap c (G z)) :
    ∀ w ∈ F '' U, transition F G (quadraticMap c w) = quadraticMap c (transition F G w) := by
  -- BEGIN PROOF
  rintro w ⟨z, hz, rfl⟩
  obtain ⟨hf, hg⟩ := he z hz
  rw [← hf]
  simpa only [transition, F.symm_apply_apply] using hg
  -- END PROOF

end LeanLibrary.MarkedStraightening
