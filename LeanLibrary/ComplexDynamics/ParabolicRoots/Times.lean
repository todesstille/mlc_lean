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

theorem unit_times {p k : ℕ} {c z : ℂ} (hp : 0 < p)
    (he : minimalPeriod (quadraticMap c) z = p) (hr : IsPrimitiveRoot (value p (c,z)) k)
    {m : ℕ} (hm : 0 < m) : UnitTime c z m ↔ p*k ∣ m := by
  -- BEGIN PROOF
  have hf : (quadraticMap c)^[p] z = z := by
    rw [← he]
    exact iterate_minimalPeriod
  constructor
  · rintro ⟨_, hfix, hval⟩
    have hpt : IsPeriodicPt (quadraticMap c) m z := hfix
    have hpd : p ∣ m := he ▸ hpt.minimalPeriod_dvd
    have hdiv := (hr.pow_eq_one_iff_dvd _).mp ((period_power hp hpd hf).2.symm.trans hval)
    obtain ⟨j, rfl⟩ := hpd
    rw [Nat.mul_div_cancel_left _ hp] at hdiv
    exact (mul_dvd_mul_iff_left hp.ne').mpr hdiv
  · intro hdiv
    have hpd : p ∣ m := (dvd_mul_right p k).trans hdiv
    have hpow := period_power hp hpd hf
    refine ⟨hm, hpow.1, ?_⟩
    rw [hpow.2, hr.pow_eq_one_iff_dvd]
    obtain ⟨j, rfl⟩ := hpd
    rw [Nat.mul_div_cancel_left _ hp]
    exact (mul_dvd_mul_iff_left hp.ne').mp hdiv
  -- END PROOF

end LeanLibrary.ParabolicRoots
