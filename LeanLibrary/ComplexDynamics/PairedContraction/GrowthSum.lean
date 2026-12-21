module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem growth_sum {D E : ℝ → ℝ → Set ℂ} {H G : ℂ → ℂ} (h : Growth D H) (k : Growth E G)
    (a b : ℂ) : Growth (jointCut D E) (fun w => a * H w + b * G w) := by
  -- BEGIN PROOF
  obtain ⟨C, hC, hbound⟩ := h
  obtain ⟨C', hC', kbound⟩ := k
  refine ⟨‖a‖ * C + ‖b‖ * C', add_nonneg (mul_nonneg (norm_nonneg _) hC)
    (mul_nonneg (norm_nonneg _) hC'), ?_⟩
  intro R t ht ht' w hw
  calc
    ‖a * H w + b * G w‖ ≤ ‖a * H w‖ + ‖b * G w‖ := norm_add_le _ _
    _ ≤ ‖a‖ * (C / t ^ 2) + ‖b‖ * (C' / t ^ 2) := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hbound R t ht ht' w hw.1) (norm_nonneg a))
        (mul_le_mul_of_nonneg_left (kbound R t ht ht' w hw.2) (norm_nonneg b))
    _ = _ := by rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  -- END PROOF

end LeanLibrary.PairedContraction
