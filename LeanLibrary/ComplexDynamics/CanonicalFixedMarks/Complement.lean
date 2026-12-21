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

theorem other_complement {c x y : ℂ} (hx : quadraticMap c x = x)
    (hy : quadraticMap c y = y) (hn : x ≠ y) : x = 1-y := by
  -- BEGIN PROOF
  rw [quadraticMap_def] at hx hy
  have hz : (x - y) * (x + y - 1) = 0 := by
    linear_combination hx - hy
  have hsum : x + y - 1 = 0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)
  linear_combination hsum
  -- END PROOF

end LeanLibrary.CanonicalFixedMarks
