module

public import LeanLibrary.ComplexDynamics.PrimaryComponent.Defs

public section

namespace LeanLibrary.PrimaryComponent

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
open LeanLibrary.FixedPointAccess
open LeanLibrary.HyperbolicComponents LeanLibrary.CanonicalRays
open LeanLibrary.RayPersistence
open LeanLibrary.HyperbolicLanding
open LeanLibrary.ClosedComponents LeanLibrary.HyperbolicBoundary LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint
open LeanLibrary.CardioidPortrait LeanLibrary.PeriodicLanding LeanLibrary.PeriodicDirections LeanLibrary.ParabolicAccess
open LeanLibrary.RootRaySpecialization
open LeanLibrary.SignedRayPortrait LeanLibrary.UnitFractionOrbit LeanLibrary.LiftedPortrait
open LeanLibrary.ChildRayPortrait
open LeanLibrary.BoundaryExtension LeanLibrary.SatelliteAttachment

theorem marked_period {b c x u : ℂ} {p : ℕ} (h : MatchesRoot b c x)
    (hp : 0 < p) (hb : IsPrimitiveRoot b p) (hu : u ∈ fixedAccess c x) :
    exactDirection p u := by
  -- BEGIN PROOF
  have hu' : u ∈ fixedAccess (cardioidParam b) (b / 2) := h.portrait ▸ hu
  obtain ⟨v, hv, he⟩ := primary_full hp hb
  have ho : u ∈ angularOrbit p v := he ▸ hu'
  obtain ⟨i, _, rfl⟩ := ho
  have hc := (primitive_witness hp hb).1
  obtain ⟨hf, hd⟩ := cardioid_fixed b
  exact exact_at_primitive hc hp hb hf hd (iterated_direction hv.1 i) hu'.2
  -- END PROOF

end LeanLibrary.PrimaryComponent
