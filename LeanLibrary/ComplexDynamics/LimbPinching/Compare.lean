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

theorem compare_roots {p : ℕ} {u c x b : ℂ} (hp : 0 < p) (hb : IsPrimitiveRoot b p)
    (hu : periodicDirection p u) (hk : u ∈ fixedAccess (cardioidParam b) (b/2))
    (hc : c ∈ closure mainCardioid) (hx : quadraticMap c x = x)
    (hd : ‖deriv (quadraticMap c) x‖ = 1) (hl : landsAt c u x)
    (he : deriv ((quadraticMap c)^[p]) x = 1) : c = cardioidParam b := by
  -- BEGIN PROOF
  obtain ⟨hbClosure, hbFix, hbNorm, _⟩ := pair_root_limit (primitive_norm hp hb)
  exact unique_parameter hp hu (cardioid_limit hc).1 (cardioid_limit hbClosure).1 hx hbFix
    (by simpa only [deriv_quadraticMap] using hd)
    (by simpa only [deriv_quadraticMap] using hbNorm)
    hl hk.2 he (primary_derivative hb)
  -- END PROOF

end LeanLibrary.LimbPinching
