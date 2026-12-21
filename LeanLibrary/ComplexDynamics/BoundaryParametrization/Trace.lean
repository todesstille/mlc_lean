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

theorem continuous_trace {g : ℂ → ℂ}
    (hi : ∀ t : ℝ, 0 < t → ContinuousOn (fun u => dynRay g u t) directionsCircle)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ u : ℂ, ‖u‖ = 1 → ∀ t : ℝ, 0 < t → t < T →
      dist (traceRay g u) (dynRay g u t) ≤ ε) :
    ContinuousOn (traceRay g) directionsCircle := by
  -- BEGIN PROOF
  have hlim : TendstoUniformlyOn (fun t u => dynRay g u t) (traceRay g)
      (𝓝[>] (0 : ℝ)) directionsCircle := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨T, hT, ht⟩ := hu (ε / 2) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hT] with t hs
    intro u hu
    rw [directionsCircle, mem_sphere, dist_zero_right] at hu
    exact (ht u hu t hs.1 hs.2).trans_lt (by linarith)
  have hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousOn (fun u => dynRay g u t) directionsCircle :=
    eventually_mem_nhdsWithin.mono fun t ht => hi t ht
  exact hlim.continuousOn hc.frequently
  -- END PROOF

end LeanLibrary.BoundaryParametrization
