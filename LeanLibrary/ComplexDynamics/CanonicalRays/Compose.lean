module

public import LeanLibrary.ComplexDynamics.CanonicalRays.Defs

public section

namespace LeanLibrary.CanonicalRays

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
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability

theorem ray_continuity {u : ℂ} (he : ContinuousOn externalAt (mandelbrotSet ×ˢ puncturedBall))
    (hc : Continuous (fun p : ℂ × ℝ => (p.1, radiusPoint u p.2)))
    (hm : MapsTo (fun p : ℂ × ℝ => (p.1, radiusPoint u p.2))
      (mandelbrotSet ×ˢ Ioi 0) (mandelbrotSet ×ˢ puncturedBall)) :
    ContinuousOn (rayAt u) (mandelbrotSet ×ˢ Ioi 0) := by
  -- BEGIN PROOF
  have hcomp : ContinuousOn (externalAt ∘ fun p : ℂ × ℝ ↦ (p.1, radiusPoint u p.2))
      (mandelbrotSet ×ˢ Ioi 0) := he.comp hc.continuousOn hm
  unfold rayAt dynRay
  simpa only [Function.comp_def, externalAt] using hcomp
  -- END PROOF

end LeanLibrary.CanonicalRays
