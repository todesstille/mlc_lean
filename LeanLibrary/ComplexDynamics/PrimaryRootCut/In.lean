module

public import LeanLibrary.ComplexDynamics.PrimaryRootCut.Defs

public section

namespace LeanLibrary.PrimaryRootCut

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
open LeanLibrary.LimbPinching

theorem region_includes {H S : Set ℂ} {p : ℕ} {u b : ℂ} (hp : 1 < p)
    (hb : IsPrimitiveRoot b p) (h : fullPortrait b p H)
    (hk : u ∈ fixedAccess (cardioidParam b) (b/2)) (hn : (S ∩ H).Nonempty) :
    (S ∩ pairRegion u).Nonempty := by
  -- BEGIN PROOF
  obtain ⟨c, hcS, hcH⟩ := hn
  exact ⟨c, hcS, limb_in_region hp hb h hk (component_in_limb hp h hcH)⟩
  -- END PROOF

end LeanLibrary.PrimaryRootCut
