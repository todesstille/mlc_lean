module

public import LeanLibrary.ComplexDynamics.AbelDistortion.Defs

public section

namespace LeanLibrary.AbelDistortion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem koebe_ratio {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ} (hn : z ≠ 0) (hz : ‖z‖ ≤ 5/6) :
    1/36 ≤ ‖z / f z‖ ∧ ‖z / f z‖ ≤ 4 := by
  -- BEGIN PROOF
  have hb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨hl, hu⟩ := Complex.norm_bounds_of_isSchlicht hf hb
  have hp := norm_pos_iff.mpr hn
  have hplus : 0 < (1 + ‖z‖)^2 := by positivity
  have hminus : 0 < (1 - ‖z‖)^2 := pow_pos (by linarith) _
  have hfpos : 0 < ‖f z‖ := (div_pos hp hplus).trans_le hl
  have hl' := (div_le_iff₀ hplus).mp hl
  have hu' := (le_div_iff₀ hminus).mp hu
  have hbig : (1 + ‖z‖)^2 ≤ (2 : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hsmall : (1/6 : ℝ)^2 ≤ (1 - ‖z‖)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  rw [norm_div]
  refine ⟨(le_div_iff₀ hfpos).mpr ?_, (div_le_iff₀ hfpos).mpr ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hsmall hfpos.le
    linarith
  · have hh := mul_le_mul_of_nonneg_left hbig hfpos.le
    linarith
  -- END PROOF

end LeanLibrary.AbelDistortion
