module

public import LeanLibrary.ComplexDynamics.MarkedRayTransport.Defs

public section

namespace LeanLibrary.MarkedRayTransport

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
open LeanLibrary.PrimaryComponent
open LeanLibrary.FiniteExceptions LeanLibrary.AnalyticLanding

theorem root_from_pair {p : ℕ} {b c u x : ℂ} (hc : c ∈ mandelbrotSet) (hb : ‖b‖ = 1)
    (hp : 0 < p) (hu : periodicDirection p u) (hk : u ∈ fixedAccess (cardioidParam b) (b/2))
    (hl : landsAt c u x) (hx : quadraticMap c x = x) (hr : 1 < ‖deriv (quadraticMap c) x‖) :
    MatchesRoot b c x := by
  -- BEGIN PROOF
  obtain ⟨hbM, hbfix, _, hb₀⟩ := pair_root_limit hb
  exact ⟨hx, hr, access_equality hc (cardioid_limit hbM).1 hp hu hx hbfix
    (repelling_fixed hx hr).2 hb₀ hl hk.2⟩
  -- END PROOF

end LeanLibrary.MarkedRayTransport
