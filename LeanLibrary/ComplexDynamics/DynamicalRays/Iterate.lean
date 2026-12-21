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

theorem iterate_ray {g : ℂ → ℂ} {c u : ℂ} {t : ℝ} (h : ExternalSeries c g)
    (hz : radiusPoint u t ∈ puncturedBall) (n : ℕ)
    (he : squareIter n (radiusPoint u t) = radiusPoint (squareIter n u) (2^n * t)) :
    (quadraticMap c)^[n] (dynRay g u t) = dynRay g (squareIter n u) (2^n * t) := by
  -- BEGIN PROOF
  simpa only [dynRay, he] using
    external_iterate h hz (square_iter_domain hz) (fun k => square_succ k _) n
  -- END PROOF

end LeanLibrary.DynamicalRays
