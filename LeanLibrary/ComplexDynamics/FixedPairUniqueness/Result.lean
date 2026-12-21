module

public import LeanLibrary.ComplexDynamics.FixedPairUniqueness.Cardioid
public import LeanLibrary.ComplexDynamics.FixedPairUniqueness.Exterior
public import LeanLibrary.ComplexDynamics.FixedPairUniqueness.Simple
public import LeanLibrary.ComplexDynamics.FixedPairUniqueness.ZeroOnly
public import LeanLibrary.ComplexDynamics.FixedPairUniqueness.PairDifferent
public import LeanLibrary.ComplexDynamics.FixedPairUniqueness.TwoFixed
public import LeanLibrary.ComplexDynamics.FixedPairUniqueness.CycleEnd
public import LeanLibrary.ComplexDynamics.FixedPairUniqueness.Member

public section
noncomputable section

namespace LeanLibrary.FixedPairUniqueness

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalEscape LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint LeanLibrary.RootRaySpecialization LeanLibrary.CardioidPortrait
open LeanLibrary.PrimaryRayPeriod LeanLibrary.FixedRayCycle LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ChildRayPortrait LeanLibrary.MarkedRayTransport LeanLibrary.ParabolicLanding
open LeanLibrary.FixedPointAccess LeanLibrary.AnalyticLanding LeanLibrary.PeriodicDirections

variable {c u v x : ℂ} {p : ℕ}

theorem outside_fixed (hc : c ∈ beyondCardioid) (hx : quadraticMap c x = x) :
    1 < ‖deriv (quadraticMap c) x‖ ∧ x ≠ 0 := by
  have hr := outside_repels hc (fixed_multiplier_cardioid hx)
  exact ⟨hr,(repelling_fixed hx hr).2⟩

theorem pair_membership (hc : c ∈ beyondCardioid) (hp : 0 < p) (hu : periodicDirection p u)
    (hn : u ≠ u^2) (ht : fixedPair c u) (hv : ‖v‖ = 1) (hm : v ≠ v^2) :
    fixedPair c v ↔ v ∈ angularOrbit p u := by
  obtain ⟨a,hal,ha⟩ := zero_angle_fixed hc.1 one_direction.1
  have ho := zero_only hc.1 ha (outside_fixed hc ha).2 hal one_orbit
  obtain ⟨y,hy,_⟩ := show together c u (u^2) from ht
  have hf := pair_fixed hc.1 hu.1 hy ht
  have he := periodic_pair_end hc.1 hp hu ht hy (outside_fixed hc hf).2
  rw [← he]
  constructor
  · intro hk
    obtain ⟨z,hz,_⟩ := show together c v (v^2) from hk
    have hg := pair_fixed hc.1 hv hz hk
    have hzy := other_unique ha hg hf (distinct_from_zero ho hv hz hm)
      (distinct_from_zero ho hu.1 hy hn)
    exact ⟨hv,hzy ▸ hz⟩
  · exact pair_of_member hc.1 hf

end LeanLibrary.FixedPairUniqueness
