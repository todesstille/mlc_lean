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

theorem other_unique {c x y z : ℂ} (hx : quadraticMap c x = x)
    (hy : quadraticMap c y = y) (hz : quadraticMap c z = z)
    (ha : y ≠ x) (hb : z ≠ x) : y = z := by
  -- BEGIN PROOF
  have hsum (w : ℂ) (hw : quadraticMap c w = w) (hne : w ≠ x) : w + x - 1 = 0 := by
    rw [quadraticMap_def] at hx hw
    have he : (w - x) * (w + x - 1) = 0 := by linear_combination hw - hx
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  linear_combination hsum y hy ha - hsum z hz hb
  -- END PROOF

end LeanLibrary.FixedPairUniqueness
