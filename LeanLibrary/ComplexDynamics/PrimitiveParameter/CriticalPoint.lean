module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem critical_on_cycle {c a : ℂ} {p : ℕ} (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (h0 : deriv ((quadraticMap c)^[p]) a = 0) :
    ∃ j < p, (quadraticMap c)^[j] a = 0 ∧ minimalPeriod (quadraticMap c) 0 = p := by
  -- BEGIN PROOF
  rw [Dynamics.deriv_iterate_eq_prod (fun j _ => differentiableAt_quadraticMap c _)] at h0
  obtain ⟨j, hj, hzero⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [deriv_quadraticMap] at hzero
  have hc : (quadraticMap c)^[j] a = 0 := (mul_eq_zero.mp hzero).resolve_left two_ne_zero
  have ha : a ∈ periodicPts (quadraticMap c) :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (hper.symm ▸ hp)
  exact ⟨j, Finset.mem_range.mp hj, hc, by
    simpa only [hc] using (minimalPeriod_apply_iterate ha j).trans hper⟩
  -- END PROOF

end LeanLibrary.PrimitiveParameter
