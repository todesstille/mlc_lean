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

theorem no_opposite_access {g : ℂ → ℂ} {c x : ℂ} (h : ExteriorChart c g) (hx : x ≠ 0) :
    ∀ a ∈ allAccess g x, ∀ b ∈ allAccess g x, a ≠ -b := by
  -- BEGIN PROOF
  intro a ha b hb he
  have hl : Lands g (-b) x := he ▸ ha.2
  exact opposite_tip hx (landing_unique hl (negative_end ⟨h, hb.1, hb.2⟩).landing)
  -- END PROOF

end LeanLibrary.FixedPointAccess
