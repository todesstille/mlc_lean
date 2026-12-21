module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem critical_center {p : ℕ} {c : ℂ} (hp : 0 < p) (hc : c ∈ locus p)
    (hm : ∀ z, Attracts p c z → mu p c = value p (c,z)) :
    mu p c = 0 ↔ minimalPeriod (quadraticMap c) (0 : ℂ) = p := by
  -- BEGIN PROOF
  have hprod (z : ℂ) : value p (c, z) = ∏ i ∈ Finset.range p, 2 * (quadraticMap c)^[i] z := by
    change deriv ((quadraticMap c)^[p]) z = _
    rw [Dynamics.deriv_iterate_eq_prod (fun _ _ => differentiableAt_quadraticMap c _)]
    simp only [deriv_quadraticMap]
  constructor
  · intro hzero
    obtain ⟨z, hz⟩ := hc
    rw [hm z hz, hprod] at hzero
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hzero
    have hzi := (mul_eq_zero.mp hi).resolve_left two_ne_zero
    have hperiod : z ∈ periodicPts (quadraticMap c) :=
      minimalPeriod_pos_iff_mem_periodicPts.mp (hz.period.symm ▸ hp)
    have he := minimalPeriod_apply_iterate hperiod i
    rw [hzi] at he
    exact he.trans hz.period
  · intro hperiod
    have hv : value p (c, (0 : ℂ)) = 0 := by
      rw [hprod]
      refine Finset.prod_eq_zero_iff.mpr ⟨0, Finset.mem_range.mpr hp, ?_⟩
      rw [Function.iterate_zero_apply, mul_zero]
    have hnorm : ‖value p (c, (0 : ℂ))‖ < 1 := by
      rw [hv, norm_zero]
      exact zero_lt_one
    exact (hm 0 ⟨hp, hperiod, hnorm⟩).trans hv
  -- END PROOF

end LeanLibrary.HyperbolicComponents
