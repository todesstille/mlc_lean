module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Defs

public section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem half_bound {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1/2))
    (h0 : ratio f 0 = 1) (he : z ≠ 0 → ratio f z = z / f z) :
    ‖ratio f z‖ ≤ 9/4 := by
  -- BEGIN PROOF
  by_cases hzero : z = 0
  · rw [hzero, h0, norm_one]
    norm_num
  · have hz' : ‖z‖ < 1 / 2 := by
      simpa only [mem_ball, dist_zero_right] using hz
    have hunit : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
    have hlower := (Complex.norm_bounds_of_isSchlicht hf hunit).1
    have hden : 0 < (1 + ‖z‖) ^ 2 := pow_pos (by positivity) 2
    have hpos : 0 < ‖f z‖ := (div_pos (norm_pos_iff.mpr hzero) hden).trans_le hlower
    rw [he hzero, norm_div]
    calc
      ‖z‖ / ‖f z‖ ≤ (1 + ‖z‖) ^ 2 := by
        apply (div_le_iff₀ hpos).mpr
        rw [mul_comm]
        exact (div_le_iff₀ hden).mp hlower
      _ ≤ (1 + 1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl hz'.le) 2
      _ = 9 / 4 := by norm_num
  -- END PROOF

end LeanLibrary.SchlichtReciprocal
