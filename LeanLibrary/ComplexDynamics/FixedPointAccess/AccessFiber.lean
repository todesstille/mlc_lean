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

theorem access_fiber {g : ℂ → ℂ} {c : ℂ} (h : ContinuousLanding c g) (x : ℂ) :
    allAccess g x = directionsCircle ∩ (traceRay g ⁻¹' {x}) := by
  -- BEGIN PROOF
  ext u
  constructor
  · intro hu
    have hc := (circle_properties.2 u).mpr hu.1
    have he := landing_unique (h.landing u hu.1) hu.2
    exact ⟨hc, mem_singleton_iff.mpr he⟩
  · rintro ⟨hu, he⟩
    have hn := (circle_properties.2 u).mp hu
    have hx : traceRay g u = x := mem_singleton_iff.mp he
    exact ⟨hn, hx ▸ h.landing u hn⟩
  -- END PROOF

end LeanLibrary.FixedPointAccess
