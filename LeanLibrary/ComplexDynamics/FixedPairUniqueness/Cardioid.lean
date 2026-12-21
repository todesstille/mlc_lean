module

public import LeanLibrary.ComplexDynamics.FixedPairUniqueness.Defs

public section

namespace LeanLibrary.FixedPairUniqueness

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalEscape LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint LeanLibrary.RootRaySpecialization LeanLibrary.CardioidPortrait
open LeanLibrary.PrimaryRayPeriod LeanLibrary.FixedRayCycle LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ChildRayPortrait LeanLibrary.MarkedRayTransport LeanLibrary.ParabolicLanding
open LeanLibrary.FixedPointAccess LeanLibrary.AnalyticLanding LeanLibrary.PeriodicDirections

theorem fixed_multiplier_cardioid {c x : ℂ} (hx : quadraticMap c x = x) :
    c = cardioidParam (deriv (quadraticMap c) x) := by
  -- BEGIN PROOF
  rw [deriv_quadraticMap, cardioidParam]
  change x^2 + c = x at hx
  linear_combination hx
  -- END PROOF

end LeanLibrary.FixedPairUniqueness
