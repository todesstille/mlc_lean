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

theorem periodic_pair_end {c u x : ℂ} {n : ℕ} (hc : c ∈ mandelbrotSet)
    (hn : 0 < n) (hu : periodicDirection n u) (ht : fixedPair c u)
    (hl : landsAt c u x) (hx : x ≠ 0) :
    fixedAccess c x = angularOrbit n u := by
  -- BEGIN PROOF
  exact one_access_cycle hc (chosen_chart hc) (pair_fixed hc hu.1 hl ht) hx hn hu hl
  -- END PROOF

end LeanLibrary.FixedPairUniqueness
