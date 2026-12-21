module

public import LeanLibrary.ComplexDynamics.UniformRayBand.Defs

public section

namespace LeanLibrary.UniformRayBand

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

theorem ray_rescale (g : ℂ → ℂ) {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) (v : ℝ) :
    rescale g (radiusPoint u t) v = dynRay g u (v*t) := by
  -- BEGIN PROOF
  rw [rescale, rescale_direction (ray_arg hu ht).2 v]
  rfl
  -- END PROOF

end LeanLibrary.UniformRayBand
