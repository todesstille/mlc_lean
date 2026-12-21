module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem common_scale {c : ℂ} {p : ℕ} {z : ℕ → ℂ}
    (h : Marking c p z) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i < p, ‖2 * z i‖ + 1 ≤ K := by
  -- BEGIN PROOF
  refine ⟨(∑ i ∈ Finset.range p, ‖2 * z i‖) + 1, ?_, ?_⟩
  · exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => norm_nonneg (2 * z i))
  · intro i hi
    exact add_le_add
      (Finset.single_le_sum (fun j _ => norm_nonneg (2 * z j)) (Finset.mem_range.mpr hi)) le_rfl
  -- END PROOF

end LeanLibrary.PrimitiveParameter
