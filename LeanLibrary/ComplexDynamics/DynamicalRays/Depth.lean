module

public import LeanLibrary.ComplexDynamics.DynamicalRays.Defs

public section

namespace LeanLibrary.DynamicalRays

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
open LeanLibrary.FiniteClusterLimit

theorem ray_potential {g : ℂ → ℂ} {c u : ℂ} {t : ℝ} (h : ExternalSeries c g)
    (hz : radiusPoint u t ∈ puncturedBall) (hd : depth (radiusPoint u t) = t) :
    dynRay g u t ∈ outside c ∧ potential c (dynRay g u t) = t := by
  -- BEGIN PROOF
  exact ⟨external_maps h hz, (exact_potential h hz).trans hd⟩
  -- END PROOF

end LeanLibrary.DynamicalRays
