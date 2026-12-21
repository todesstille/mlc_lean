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

theorem image_neighborhood {p : ℂ → ℂ} {K U : Set ℂ} {c : ℂ} {F : ℂ ≃ₜ ℂ}
    (hF : Straightens p K c F) (ho : IsOpen U) (hu : K ⊆ U) :
    IsOpen (F '' U) ∧ filled c ⊆ F '' U := by
  -- BEGIN PROOF
  exact ⟨F.isOpenMap _ ho, hF.filled_image ▸ image_mono hu⟩
  -- END PROOF

end LeanLibrary.MarkedStraightening
