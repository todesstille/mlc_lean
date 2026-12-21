module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs

public section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem model_size {z : ℂ} (hz : ‖z‖ ≤ 8) : ‖model z‖ ≤ 648 := by
  -- BEGIN PROOF
  have hs : ‖1 + z‖ ≤ 9 := by
    have h := norm_add_le (1 : ℂ) z
    rw [norm_one] at h
    linarith
  rw [model, norm_mul, Complex.norm_pow]
  calc
    ‖z‖ * ‖1+z‖^2 ≤ 8 * (9 : ℝ)^2 :=
      mul_le_mul hz (pow_le_pow_left₀ (norm_nonneg _) hs 2) (sq_nonneg _) (by norm_num)
    _ = 648 := by norm_num
  -- END PROOF

end LeanLibrary.NearParabolicFamily
