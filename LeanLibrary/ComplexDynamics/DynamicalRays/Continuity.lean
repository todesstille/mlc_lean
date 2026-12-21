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

theorem ray_continuous_on {g : ℂ → ℂ} {c u : ℂ} (h : ExternalSeries c g)
    (hd : ∀ t : ℝ, 0 < t → radiusPoint u t ∈ puncturedBall) :
    ContinuousOn (dynRay g u) (Ioi 0) := by
  -- BEGIN PROOF
  have hc : Continuous (radiusPoint u) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg))
  exact (analytic_external h).continuousOn.comp hc.continuousOn (fun t ht => hd t ht)
  -- END PROOF

end LeanLibrary.DynamicalRays
