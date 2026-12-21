module

public import LeanLibrary.ComplexDynamics.CompactAccess.Defs

public section

namespace LeanLibrary.CompactAccess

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
open LeanLibrary.BoundaryParametrization
open LeanLibrary.ExternalEscape LeanLibrary.FixedRayCycle

theorem pull_estimate {S : Set ℂ} {r : ℝ} (hr : 0 < r) (hu : ∀ z ∈ S, ‖z‖ = 1)
    (hg : ∀ u ∈ S, ∀ v ∈ S, r ≤ ‖u+v‖)
    (he : ∀ u v : ℂ, dist (u^2) (v^2) = ‖u+v‖ * dist u v)
    (hl : ∀ u v : ℂ, ‖u‖ = 1 → dist u v < 1/2 → 3/2 < ‖u+v‖) :
    pullsClose S (r/2) := by
  -- BEGIN PROOF
  intro u hus v hvs hd
  have hnon := dist_nonneg (x := u) (y := v)
  have hsmall : r * dist u v < r / 2 := by
    calc
      r * dist u v ≤ ‖u + v‖ * dist u v := mul_le_mul_of_nonneg_right (hg u hus v hvs) hnon
      _ = dist (u ^ 2) (v ^ 2) := (he u v).symm
      _ < r / 2 := hd
  have hd' : dist u v < 1 / 2 := by
    apply (lt_of_mul_lt_mul_left _ hr.le)
    linarith
  rw [he]
  exact mul_le_mul_of_nonneg_right (hl u v (hu u hus) hd').le hnon
  -- END PROOF

end LeanLibrary.CompactAccess
