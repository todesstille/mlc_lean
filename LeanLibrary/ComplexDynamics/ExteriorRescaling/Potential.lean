module

public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Defs

public section

namespace LeanLibrary.ExteriorRescaling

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

theorem rescale_potential {c z w : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g)
    (hd : rescaledArg z w ∈ puncturedBall) (he : depth (rescaledArg z w) = depth z * w.re) :
    rescale g z w ∈ outside c ∧ potential c (rescale g z w) = depth z * w.re := by
  -- BEGIN PROOF
  exact ⟨external_maps h hd, (exact_potential h hd).trans he⟩
  -- END PROOF

end LeanLibrary.ExteriorRescaling
