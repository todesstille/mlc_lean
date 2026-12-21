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

theorem approach_trace {g : ℂ → ℂ} {x : ℂ} {a : ℕ → ℂ} (ha : Approach a)
    (hl : Tendsto (fun n => externalPoint g (a n)) atTop (𝓝 x))
    (hr : ∀ z ∈ puncturedBall, ∃ u, ‖u‖ = 1 ∧ radiusPoint u (depth z) = z)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ u : ℂ, ‖u‖ = 1 → ∀ t : ℝ, 0 < t → t < T →
      dist (traceRay g u) (dynRay g u t) ≤ ε) :
    x ∈ closure (traceRay g '' directionsCircle) := by
  -- BEGIN PROOF
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hsmall : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨T, hT, hbound⟩ := hu (ε / 3) hsmall
  obtain ⟨n, hn, hnear⟩ :=
    ((ha.limit.eventually (Iio_mem_nhds hT)).and (hl.eventually (ball_mem_nhds x hsmall))).exists
  obtain ⟨u, hunit, he⟩ := hr (a n) (ha.domain n)
  have hc : u ∈ directionsCircle := by
    change u ∈ sphere (0 : ℂ) 1
    rw [mem_sphere, dist_zero_right, hunit]
  have hb := hbound u hunit (depth (a n)) (depth_pos (ha.domain n)) hn
  rw [dynRay, he] at hb
  refine ⟨traceRay g u, mem_image_of_mem _ hc, ?_⟩
  have hd := mem_ball.mp hnear
  rw [dist_comm x (traceRay g u)]
  linarith [dist_triangle (traceRay g u) (externalPoint g (a n)) x]
  -- END PROOF

end LeanLibrary.BoundaryParametrization
