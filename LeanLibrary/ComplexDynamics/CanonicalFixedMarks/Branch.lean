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

theorem beta_germ {c : ℂ} (hc : c ∈ mandelbrotSet) (hl : landsAt c 1 (betaPoint c))
    (hr : 1 < ‖deriv (quadraticMap c) (betaPoint c)‖) :
    ∃ B, RayMark 1 c 1 (betaPoint c) B := by
  -- BEGIN PROOF
  obtain ⟨B, hB, _⟩ := landing_branch hc norm_one zero_lt_one one_direction.1.2 hl
    (by simpa only [Function.iterate_one] using hr)
  exact ⟨B, hB⟩
  -- END PROOF

end LeanLibrary.CanonicalFixedMarks
