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

theorem complement_germ {c : ℂ} {B : ℂ → ℂ} (h : RayMark 1 c 1 (betaPoint c) B)
    (he : ∀ᶠ d in 𝓝[mandelbrotSet] c, B d = betaPoint d)
    (hf : ∀ d x : ℂ, quadraticMap d x = x → quadraticMap d (1-x) = 1-x) :
    FixedGerms c (fun d => 1 - B d) B := by
  -- BEGIN PROOF
  refine ⟨h, analyticAt_const.fun_sub h.analytic, Eventually.of_forall fun _ => rfl, ?_, ?_⟩
  · filter_upwards [h.fixed] with d hd
    exact hf d (B d) (by simpa only [iterate_one] using hd)
  · filter_upwards [he] with d hd
    exact ⟨congrArg (fun z : ℂ => 1 - z) hd, hd⟩
  -- END PROOF

end LeanLibrary.CanonicalFixedMarks
