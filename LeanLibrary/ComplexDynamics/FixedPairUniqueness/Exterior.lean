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

theorem outside_repels {c x : ℂ} (hc : c ∈ beyondCardioid)
    (he : c = cardioidParam (deriv (quadraticMap c) x)) : 1 < ‖deriv (quadraticMap c) x‖ := by
  -- BEGIN PROOF
  rcases lt_trichotomy ‖deriv (quadraticMap c) x‖ 1 with hlt | heq | hgt
  · have hm : c ∈ mainCardioid := mem_mainCardioid_iff.mpr ⟨_, hlt, he⟩
    exact (hc.2 (subset_closure hm)).elim
  · have hm := cardioid_boundary heq cardioid_image
    rw [← he] at hm
    exact (hc.2 hm).elim
  · exact hgt
  -- END PROOF

end LeanLibrary.FixedPairUniqueness
