module

public import LeanLibrary.ComplexDynamics.ParabolicRoots.Defs

public section

namespace LeanLibrary.ParabolicRoots

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization
open LeanLibrary.RationalAttachments LeanLibrary.InteriorPeriods
open LeanLibrary.HyperbolicBoundary

theorem unit_time_period {m : ℕ} {c z : ℂ} (h : UnitTime c z m) :
    ∃ n, Parabolic n c ∧ n ∣ m := by
  -- BEGIN PROOF
  let p := minimalPeriod (quadraticMap c) z
  have hf : IsPeriodicPt (quadraticMap c) m z := h.2.1
  have hp : 0 < p := hf.minimalPeriod_pos h.1
  have hdiv : p ∣ m := hf.minimalPeriod_dvd
  have hpow : value p (c, z) ^ (m / p) = 1 :=
    (period_power hp hdiv iterate_minimalPeriod).2.symm.trans h.2.2
  let k := orderOf (value p (c, z))
  have hkdiv : k ∣ m / p := orderOf_dvd_of_pow_eq_one hpow
  have hk : 0 < k := Nat.pos_of_dvd_of_pos hkdiv (Nat.div_pos (hf.minimalPeriod_le h.1) hp)
  have heq : p * (m / p) = m := Nat.mul_div_cancel' hdiv
  exact ⟨p * k, ⟨p, k, z, hp, hk, rfl, rfl, IsPrimitiveRoot.orderOf _⟩,
    heq ▸ Nat.mul_dvd_mul_left p hkdiv⟩
  -- END PROOF

end LeanLibrary.ParabolicRoots
