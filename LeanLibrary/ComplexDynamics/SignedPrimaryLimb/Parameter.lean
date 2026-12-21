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

theorem side_root_iff {b c : ℂ} (hf : quadraticMap c (alphaPoint c) = alphaPoint c)
    (hr : alphaPoint (cardioidParam b) = b/2) :
    dividingMultiplier c = b ↔ c = cardioidParam b := by
  -- BEGIN PROOF
  constructor
  · intro hm
    have hc := fixed_multiplier_cardioid hf
    rw [deriv_quadraticMap, ← dividingMultiplier, hm] at hc
    exact hc
  · intro he
    rw [he]
    exact alpha_multiplier hr
  -- END PROOF

end LeanLibrary.SignedPrimaryLimb
