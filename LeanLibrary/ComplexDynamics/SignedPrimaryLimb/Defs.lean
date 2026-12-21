module

public import LeanLibrary.ComplexDynamics.PrimaryLimbComponent.Result

@[expose] public section
noncomputable section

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

def signedLimb (b : ℂ) (p : ℕ) (a : ℝ) (H : Set ℂ) : Prop :=
  fullPortrait b p H ∧
  IsCompact (attachedSide b H) ∧ IsConnected (attachedSide b H) ∧
  (∀ z ∈ H, attachedSide b H =
    insert (cardioidParam b) (connectedComponentIn (mandelbrotSet \ {cardioidParam b}) z)) ∧
  ∀ c ∈ attachedSide b H,
    c ∈ mandelbrotSet ∧ alphaPoint c ≠ 0 ∧ quadraticMap c (alphaPoint c) = alphaPoint c ∧
    (dividingMultiplier c = b ↔ c = cardioidParam b) ∧
    (∃ L : ℂ → ℂ, AnalyticAt ℂ L c ∧ L =ᶠ[𝓝[mandelbrotSet] c] dividingMultiplier ∧
      ∀ᶠ d in 𝓝 c, cardioidParam (L d) = d) ∧
    ∀ θ : ℝ, landsAt c (direction θ) (alphaPoint c) ↔
      ∃ i : ℕ, i < p ∧ direction ((2:ℝ)^i * a) = direction θ

end LeanLibrary.SignedPrimaryLimb
