module

public import LeanLibrary.ComplexDynamics.SignedPrimaryLimb.Defs

public section

namespace LeanLibrary.SignedPrimaryLimb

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
open LeanLibrary.PrimaryRootCut
open LeanLibrary.PrimaryLimbComponent

theorem side_ray_list {b c : ℂ} {p : ℕ} {a : ℝ} (hs : signedPortrait b p a)
    (he : fixedAccess c (alphaPoint c) = fixedAccess (cardioidParam b) (b/2)) :
    ∀ θ : ℝ, landsAt c (direction θ) (alphaPoint c) ↔
      ∃ i : ℕ, i < p ∧ direction ((2:ℝ)^i * a) = direction θ := by
  -- BEGIN PROOF
  intro θ
  rw [← hs.2 θ]
  have hm := Set.ext_iff.mp he (direction θ)
  exact ⟨fun hl => (hm.mp ⟨direction_norm θ, hl⟩).2,
    fun hl => (hm.mpr ⟨direction_norm θ, hl⟩).2⟩
  -- END PROOF

end LeanLibrary.SignedPrimaryLimb
