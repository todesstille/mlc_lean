module

public import LeanLibrary.ComplexDynamics.FixedPointAccess.Defs

public section

namespace LeanLibrary.FixedPointAccess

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
open LeanLibrary.CompactAccess
open LeanLibrary.PrimaryPortrait
open LeanLibrary.PeriodicFiber
open LeanLibrary.FullPrimaryPortrait LeanLibrary.SemicircleLift LeanLibrary.RayExceptions LeanLibrary.PrimaryRayPeriod

theorem repelling_fixed {c x : ℂ} (hx : quadraticMap c x = x) (hr : 1 < ‖deriv (quadraticMap c) x‖) :
    x ∈ juliaBoundary c ∧ x ≠ 0 := by
  -- BEGIN PROOF
  have hp : IsPeriodicPt (quadraticMap c) 1 x := by
    change (quadraticMap c)^[1] x = x
    simpa only [Function.iterate_one] using hx
  have hd : 1 < ‖deriv ((quadraticMap c)^[1]) x‖ := by
    simpa only [Function.iterate_one] using hr
  refine ⟨?_, ?_⟩
  · rw [boundary_julia]
    exact repelling_in_julia Nat.one_pos hp hd
  · intro he
    rw [he, deriv_quadraticMap, mul_zero, norm_zero] at hr
    exact (not_lt_of_ge zero_le_one) hr
  -- END PROOF

end LeanLibrary.FixedPointAccess
