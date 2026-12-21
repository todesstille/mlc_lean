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

theorem access_compact {g : ℂ → ℂ} {c x : ℂ} (h : ContinuousLanding c g)
    (he : allAccess g x = directionsCircle ∩ (traceRay g ⁻¹' {x})) :
    IsCompact (allAccess g x) := by
  -- BEGIN PROOF
  rw [he]
  exact circle_properties.1.of_isClosed_subset
    (h.continuous.preimage_isClosed_of_isClosed circle_properties.1.isClosed isClosed_singleton)
    inter_subset_left
  -- END PROOF

end LeanLibrary.FixedPointAccess
