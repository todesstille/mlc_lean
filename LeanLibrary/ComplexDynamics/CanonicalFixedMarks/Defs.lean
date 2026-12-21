module

public import LeanLibrary.ComplexDynamics.PrimaryLimbPortrait.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CanonicalFixedMarks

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

def betaPoint (c : ℂ) := landingPoint c 1
def alphaPoint (c : ℂ) := 1 - betaPoint c
def dividingMultiplier (c : ℂ) := 2 * alphaPoint c

structure FixedGerms (c : ℂ) (A B : ℂ → ℂ) : Prop where
  beta : RayMark 1 c 1 (betaPoint c) B
  alpha : AnalyticAt ℂ A c
  relation : ∀ᶠ d in 𝓝 c, A d = 1 - B d
  fixed : ∀ᶠ d in 𝓝 c, quadraticMap d (A d) = A d
  agrees : ∀ᶠ d in 𝓝[mandelbrotSet] c, A d = alphaPoint d ∧ B d = betaPoint d

end LeanLibrary.CanonicalFixedMarks
