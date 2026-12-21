module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem transport_bound {c : ℂ} {p : ℕ} {z d : ℕ → ℂ}
    (h : Cycle c p z d) :
    ∃ K : ℝ, 0 < K ∧ ∀ i < p, ‖d i‖^2 ≤ K * ‖d (i+1)‖ := by
  -- BEGIN PROOF
  let a (i : ℕ) : ℝ := ‖d i‖ ^ 2 / ‖d (i + 1)‖
  have ha (i : ℕ) : 0 ≤ a i := div_nonneg (sq_nonneg _) (norm_nonneg _)
  let T := ∑ i ∈ Finset.range p, a i
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => ha i
  refine ⟨1 + T, add_pos_of_pos_of_nonneg zero_lt_one hT, ?_⟩
  intro i hi
  have hd : 0 < ‖d (i + 1)‖ := norm_pos_iff.mpr (h.regular _ (Nat.succ_le_of_lt hi))
  apply (div_le_iff₀ hd).mp
  have hle : a i ≤ T := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_range.mpr hi)
  exact hle.trans (by linarith)
  -- END PROOF

end LeanLibrary.MultiplierRegularity
