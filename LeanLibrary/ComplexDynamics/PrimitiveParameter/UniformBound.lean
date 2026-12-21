module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem simple_bound (p : ℕ) (z u : ℕ → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R t : ℝ), 0 < t →
      ∀ w ∈ cut p z (fun _ => 1) R t, ‖simpleForm p z u w‖ ≤ C / t := by
  -- BEGIN PROOF
  refine ⟨∑ i ∈ Finset.range p, ‖u i‖, Finset.sum_nonneg (fun i _ => norm_nonneg (u i)), ?_⟩
  intro R t ht w hw
  rw [simpleForm, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hd : t ≤ ‖w - z i‖ := by
    apply le_of_not_gt
    intro hlt
    exact hw.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, by
      simpa only [mem_ball, dist_eq_norm, mul_one] using hlt⟩⟩)
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) ht hd
  -- END PROOF

end LeanLibrary.PrimitiveParameter
