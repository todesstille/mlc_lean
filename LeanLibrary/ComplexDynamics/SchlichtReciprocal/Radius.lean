module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Defs

public section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem small_preimage {f : ℂ → ℂ} (hf : IsSchlicht f) {y : ℂ} (hy : ‖y‖ ≤ 2/27) :
    ∃ z : ℂ, ‖z‖ ≤ 1/10 ∧ f z = y := by
  -- BEGIN PROOF
  have hyball : y ∈ ball (0 : ℂ) (1/4) := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨z, hz, hzy⟩ := ball_one_fourth_subset_image_of_isSchlicht hf hyball
  refine ⟨z, ?_, hzy⟩
  have hbound := (norm_bounds_of_isSchlicht hf hz).1
  rw [hzy] at hbound
  have hle := (div_le_iff₀ (by positivity : 0 < (1 + ‖z‖)^2)).mp (hbound.trans hy)
  have hsq : ‖z‖^2 ≤ ‖z‖ := by
    simpa only [pow_two, one_mul] using
      mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg z)
  nlinarith only [hle, hsq]
  -- END PROOF

end LeanLibrary.SchlichtReciprocal
