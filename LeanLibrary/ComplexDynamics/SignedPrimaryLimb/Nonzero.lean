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

theorem side_nonzero {b c : ℂ} (hb : ‖b‖ = 1)
    (hm : dividingMultiplier c = b ∨ 1 < ‖dividingMultiplier c‖) : alphaPoint c ≠ 0 := by
  -- BEGIN PROOF
  intro ha
  have hzero : dividingMultiplier c = 0 := by rw [dividingMultiplier, ha, mul_zero]
  rw [hzero] at hm
  rcases hm with he | hlt
  · rw [← he, norm_zero] at hb
    exact zero_ne_one hb
  · rw [norm_zero] at hlt
    linarith
  -- END PROOF

end LeanLibrary.SignedPrimaryLimb
