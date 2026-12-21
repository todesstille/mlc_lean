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

theorem trace_uniform {g : ℂ → ℂ} (h : uniformTails g) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ u : ℂ, ‖u‖ = 1 → ∀ t : ℝ, 0 < t → t < T →
      dist (traceRay g u) (dynRay g u t) ≤ ε := by
  -- BEGIN PROOF
  obtain ⟨T, hT, htail⟩ := h ε he
  exact ⟨T, hT, fun u hu t ht hlt => trace_bound htail hu (trace_lands (ray_cauchy h hu)) ht hlt⟩
  -- END PROOF

end LeanLibrary.BoundaryParametrization
