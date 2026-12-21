module

public import LeanLibrary.ComplexDynamics.ChildRayPortrait.Defs

public section

namespace LeanLibrary.ChildRayPortrait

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

theorem locus_pair {q : ℕ} {c u : ℂ} (hq : 1 < q) (hc : c ∈ locus q)
    (hu : ‖u‖ = 1) (ht : fixedPair c u) :
    ∃ x, landsAt c u x ∧ quadraticMap c x = x ∧ 1 < ‖deriv (quadraticMap c) x‖ ∧ x ≠ 0 := by
  -- BEGIN PROOF
  obtain ⟨x, hl, hsq⟩ := ht
  have hx := pair_fixed (interior_subset (locus_interior q hc)) hu hl ⟨x, hl, hsq⟩
  have hr := fixed_repels hq hc hx
  exact ⟨x, hl, hx, hr, (repelling_fixed hx hr).2⟩
  -- END PROOF

end LeanLibrary.ChildRayPortrait
