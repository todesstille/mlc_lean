module

public import LeanLibrary.ComplexDynamics.CanonicalFixedMarks.Defs

public section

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

theorem beta_agrees {c : ℂ} {B : ℂ → ℂ} (h : RayMark 1 c 1 (betaPoint c) B)
    (hl : ∀ d ∈ mandelbrotSet, landsAt d 1 (betaPoint d)) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, B d = betaPoint d := by
  -- BEGIN PROOF
  filter_upwards [h.landing, self_mem_nhdsWithin] with d hd hm
  exact landing_unique hd (hl d hm)
  -- END PROOF

end LeanLibrary.CanonicalFixedMarks
