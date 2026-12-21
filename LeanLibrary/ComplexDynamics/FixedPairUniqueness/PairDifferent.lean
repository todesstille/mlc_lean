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

theorem distinct_from_zero {c x y u : ℂ} (hx : fixedAccess c x = {1})
    (hu : ‖u‖ = 1) (hl : landsAt c u y) (hn : u ≠ u^2) : y ≠ x := by
  -- BEGIN PROOF
  intro hxy
  rw [hxy] at hl
  have hm : u ∈ fixedAccess c x := ⟨hu, hl⟩
  rw [hx] at hm
  obtain rfl := Set.mem_singleton_iff.mp hm
  exact hn (by simp)
  -- END PROOF

end LeanLibrary.FixedPairUniqueness
