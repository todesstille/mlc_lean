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

theorem radius_representation {z : ℂ} (hz : z ∈ puncturedBall) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ radiusPoint u (depth z) = z := by
  -- BEGIN PROOF
  have hz0 : z ≠ 0 := fun h => hz.2 (mem_singleton_iff.mpr h)
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), div_self hn]
  · rw [radiusPoint, ← depth_radius hz]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)
  -- END PROOF

end LeanLibrary.BoundaryParametrization
