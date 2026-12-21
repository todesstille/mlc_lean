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

theorem zero_only {c x : ℂ} (hc : c ∈ mandelbrotSet) (hx : quadraticMap c x = x)
    (hn : x ≠ 0) (hl : landsAt c 1 x) (he : angularOrbit 1 1 = {1}) :
    fixedAccess c x = {1} := by
  -- BEGIN PROOF
  exact (one_access_cycle hc (chosen_chart hc) hx hn (by decide : 0 < (1 : ℕ))
    one_direction.1 hl).trans he
  -- END PROOF

end LeanLibrary.FixedPairUniqueness
