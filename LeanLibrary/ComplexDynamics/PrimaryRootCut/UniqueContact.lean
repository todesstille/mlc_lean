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

theorem component_contact {p : ℕ} {b : ℂ} {H : Set ℂ} (hp : 1 < p) (hb : IsPrimitiveRoot b p)
    (h : fullPortrait b p H) : closure H ∩ closure mainCardioid = {cardioidParam b} := by
  -- BEGIN PROOF
  apply Set.Subset.antisymm
  · intro c hc
    rw [← limb_pinches hp hb h]
    exact ⟨closure_mono (component_in_limb hp h) hc.1, hc.2⟩
  · apply singleton_subset_iff.mpr
    exact ⟨attachment_closure h, (pair_root_limit (unit_root hp hb).1).1⟩
  -- END PROOF

end LeanLibrary.PrimaryRootCut
