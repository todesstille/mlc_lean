module

public import LeanLibrary.ComplexDynamics.FixedPairClopen.Defs

public section

namespace LeanLibrary.FixedPairClopen

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalEscape LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint LeanLibrary.RootRaySpecialization LeanLibrary.CardioidPortrait
open LeanLibrary.PrimaryRayPeriod LeanLibrary.FixedRayCycle LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ChildRayPortrait LeanLibrary.MarkedRayTransport LeanLibrary.ParabolicLanding
open LeanLibrary.FixedPointAccess LeanLibrary.AnalyticLanding LeanLibrary.PeriodicDirections
open LeanLibrary.FixedPairUniqueness

theorem exceptional_pair {c : ℂ} {n : ℕ} (hc : c ∈ beyondCardioid) (hn : 0 < n) (he : exceptional n c) :
    ∃ v : ℂ, ∃ p : ℕ, 0 < p ∧ periodicDirection p v ∧ v ≠ v^2 ∧ fixedPair c v := by
  -- BEGIN PROOF
  obtain ⟨x, hx, hfix⟩ := zero_angle_fixed hc.1 one_direction.1
  obtain ⟨hy, hne⟩ := other_fixed hfix (outside_fixed hc hfix).1
  obtain ⟨v, p, hp, hv, hl, _⟩ := exceptional_access hc.1 hn he hy (outside_fixed hc hy).1
  exact ⟨v, p, hp, hv.1, not_one_ray hx hl hne hv.1.1 one_direction.2,
    pair_from_ray hc.1 hy hv.1.1 hl⟩
  -- END PROOF

end LeanLibrary.FixedPairClopen
