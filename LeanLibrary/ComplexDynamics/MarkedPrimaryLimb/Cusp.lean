module

public import LeanLibrary.ComplexDynamics.MarkedPrimaryLimb.Defs

public section

namespace LeanLibrary.MarkedPrimaryLimb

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

theorem multiple_at_cusp {x : ℂ} (hx : quadraticMap (1/4) x = x) :
    deriv (quadraticMap (1/4)) x = 1 := by
  -- BEGIN PROOF
  rw [quadraticMap_def] at hx
  have hsq : (2 * x - 1)^2 = 0 := by linear_combination 4 * hx
  rw [pow_two, mul_self_eq_zero] at hsq
  rw [deriv_quadraticMap]
  exact sub_eq_zero.mp hsq
  -- END PROOF

end LeanLibrary.MarkedPrimaryLimb
