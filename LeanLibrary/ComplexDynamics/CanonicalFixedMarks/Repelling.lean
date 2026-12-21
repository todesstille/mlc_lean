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

theorem beta_repelling {c : ℂ} (hc : c ∈ mandelbrotSet) (hn : c ≠ 1/4)
    (hl : landsAt c 1 (betaPoint c)) (hd : deriv (quadraticMap c) (betaPoint c) ≠ 1) :
    1 < ‖deriv (quadraticMap c) (betaPoint c)‖ := by
  -- BEGIN PROOF
  have hs := snail_for_ray (chosen_chart hc) one_direction.1.1
    (by decide : 0 < (1 : ℕ)) one_direction.1.2 hl
  rw [iterate_one] at hs
  exact hs.resolve_right hd
  -- END PROOF

end LeanLibrary.CanonicalFixedMarks
