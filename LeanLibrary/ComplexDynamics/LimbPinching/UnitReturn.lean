module

public import LeanLibrary.ComplexDynamics.LimbPinching.Defs

public section

namespace LeanLibrary.LimbPinching

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalEscape LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint LeanLibrary.RootRaySpecialization LeanLibrary.CardioidPortrait
open LeanLibrary.PrimaryRayPeriod LeanLibrary.FixedRayCycle LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ChildRayPortrait LeanLibrary.MarkedRayTransport LeanLibrary.ParabolicLanding
open LeanLibrary.FixedPointAccess LeanLibrary.AnalyticLanding LeanLibrary.PeriodicDirections
open LeanLibrary.FixedPairUniqueness
open LeanLibrary.FixedPairClopen
open LeanLibrary.PrimaryComponent LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait
open LeanLibrary.SatelliteAttachment LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension
open LeanLibrary.PrimaryLimbPortrait
open LeanLibrary.ParabolicAccess LeanLibrary.PeriodicLanding
open LeanLibrary.CanonicalFixedMarks
open LeanLibrary.MarkedPrimaryLimb
open LeanLibrary.SemicircleLift LeanLibrary.ParabolicAngleSum LeanLibrary.ClosedRay LeanLibrary.PrimaryPortrait
open LeanLibrary.RootFromRay

theorem unit_ray_return {p : ℕ} {u c x : ℂ} (hc : c ∈ closure mainCardioid) (hp : 0 < p)
    (hu : periodicDirection p u) (hn : u ≠ u^2) (hx : quadraticMap c x = x)
    (hl : landsAt c u x) : deriv ((quadraticMap c)^[p]) x = 1 := by
  -- BEGIN PROOF
  have hl' : landsAt c (u ^ 2) x := by
    simpa only [squareIter, pow_one, iterate_one, hx] using
      lands_forward (cardioid_limit hc).1 hu.1 hl 1 (scale_tendsto 1)
  exact pair_on_boundary hc hp hu (square_period hu) hn hl hl'
  -- END PROOF

end LeanLibrary.LimbPinching
