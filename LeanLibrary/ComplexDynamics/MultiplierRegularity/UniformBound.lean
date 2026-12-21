module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem form_bound {p : ℕ} {z u : ℕ → ℂ} {r : ℕ → ℝ}
    (hp : ∀ i < p, ∀ (t : ℝ) (w : ℂ), 0 < t → t ≤ 1 → t*r i ≤ ‖w - z i‖ →
      ‖polar (z i) (u i) w‖ ≤ (1/(r i)^2 + ‖u i‖/r i) / t^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R t : ℝ), 0 < t → t ≤ 1 →
      ∀ w ∈ cut p z r R t, ‖form p z u w‖ ≤ C / t^2 := by
  -- BEGIN PROOF
  let bound (i : ℕ) : ℝ := max (1 / (r i) ^ 2 + ‖u i‖ / r i) 0
  refine ⟨∑ i ∈ Finset.range p, bound i, Finset.sum_nonneg (fun i _ => le_max_right _ _), ?_⟩
  intro R t ht ht₁ w hw
  rw [form, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hd : t * r i ≤ ‖w - z i‖ := by
    apply le_of_not_gt
    intro hdist
    exact hw.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, by simpa [mem_ball, dist_eq_norm] using hdist⟩⟩)
  exact (hp i (Finset.mem_range.mp hi) t w ht ht₁ hd).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg t))
  -- END PROOF

end LeanLibrary.MultiplierRegularity
