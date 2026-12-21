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

theorem periodic_fiber {g : ℂ → ℂ} {x : ℂ} (hk : IsCompact (allAccess g x))
    (ha : ∀ a ∈ allAccess g x, ∀ b ∈ allAccess g x, a ≠ -b)
    (hm : MapsTo (fun z : ℂ => z^2) (allAccess g x) (allAccess g x)) :
    ∀ u ∈ allAccess g x, ∃ p : ℕ, 0 < p ∧ periodicDirection p u := by
  -- BEGIN PROOF
  intro u hu
  obtain ⟨p, hp, he⟩ := compact_period hk (fun _ hz => hz.1) ha hm hu
  exact ⟨p, hp, hu.1, he⟩
  -- END PROOF

end LeanLibrary.FixedPointAccess
