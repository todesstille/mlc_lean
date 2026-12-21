module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs

public section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem disk_param_size {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖diskParam z‖ ≤ 8 := by
  -- BEGIN PROOF
  have hz' := mem_ball_zero_iff.mp hz
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hhalf : ‖z / 2‖ ≤ 1 / 2 := by rw [norm_div, htwo]; linarith
  have htri := norm_sub_norm_le (1 : ℂ) (-(z / 2))
  rw [norm_one, norm_neg, sub_neg_eq_add] at htri
  have hlow : (1 : ℝ) / 2 ≤ ‖1 + z / 2‖ := by linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hlow 2
  rw [diskParam, norm_div, norm_mul, norm_neg, htwo, norm_pow]
  apply (div_le_iff₀ (pow_pos (by linarith) 2)).mpr
  linarith
  -- END PROOF

end LeanLibrary.NearParabolicFamily
