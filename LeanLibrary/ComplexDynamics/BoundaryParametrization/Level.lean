module

public import LeanLibrary.ComplexDynamics.BoundaryParametrization.Defs

public section

namespace LeanLibrary.BoundaryParametrization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand
open LeanLibrary.RayTailContraction
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ClosedRay
open LeanLibrary.SeparatedLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential

theorem equipotential_continuous {g : ℂ → ℂ} {c : ℂ} (h : ExternalSeries c g) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun u => dynRay g u t) directionsCircle := by
  -- BEGIN PROOF
  intro u hu
  rw [directionsCircle, mem_sphere, dist_zero_right] at hu
  have hz := (ray_arg hu ht).1
  have hn : radiusPoint u t ≠ 0 := fun he => hz.2 (mem_singleton_iff.mpr he)
  have hr : Continuous (fun v => radiusPoint v t) := by
    unfold radiusPoint
    exact continuous_id.mul continuous_const
  have hg := (h.analytic _ hz.1).continuousAt.comp (x := u) hr.continuousAt
  unfold dynRay externalPoint
  exact (hg.div hr.continuousAt hn).continuousWithinAt
  -- END PROOF

end LeanLibrary.BoundaryParametrization
