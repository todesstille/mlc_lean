module

public import LeanLibrary.ComplexDynamics.RootFromRay.Defs

public section

namespace LeanLibrary.RootFromRay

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

theorem balanced_orbit {c x u : ℂ} {p : ℕ} (hc : c ∈ mandelbrotSet) (hx : quadraticMap c x = x)
    (hn : ‖2*x‖ = 1) (hp : 0 < p) (hu : periodicDirection p u)
    (hl : landsAt c u x) (hd : deriv ((quadraticMap c)^[p]) x = 1)
    (hr : (logTip (seriesAt c) x (squareIter 0 u)).re = 0) :
    BalancedLog (fun i => logTip (seriesAt c) x (squareIter i u)) p u (2*x) := by
  -- BEGIN PROOF
  have hx0 : x ≠ 0 := by
    intro he
    simp [he] at hn
  have hend : RayEnd c (seriesAt c) u x := ⟨chosen_chart hc, hu.1, hl⟩
  have horbit i := end_iterate hc hx hend i
  exact ⟨fun i => lift_exp (horbit i) hx0,
    fun i j => lifted_semicircle (horbit i) (horbit j) hx0,
    hr, parabolic_angle_sum hend hc hx hx0 hp hu hd⟩
  -- END PROOF

end LeanLibrary.RootFromRay
