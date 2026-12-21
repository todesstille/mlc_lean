module

public import LeanLibrary.ComplexDynamics.ScaledDisk.Defs

public section

namespace LeanLibrary.ScaledDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity

theorem pole_size (c : ℂ) {z : ℂ} (hz : z ∈ puncturedBall) :
    ‖highPoint c (fun _ => 4) z‖ = 4/(basinRadius c * ‖z‖) ∧
    2 ≤ ‖highPoint c (fun _ => 4) z‖ ∧ 2*‖c‖ ≤ ‖highPoint c (fun _ => 4) z‖^2 := by
  -- BEGIN PROOF
  obtain ⟨hr, hrle⟩ := basin_range c
  have hzlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (fun he => hz.2 (mem_singleton_iff.mpr he))
  have hdpos := mul_pos hr hzn
  have hdle : basinRadius c * ‖z‖ ≤ 1 := by
    calc
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hrle hzn.le
      _ ≤ 1 := by simpa using hzlt.le
  have he : ‖highPoint c (fun _ => 4) z‖ = 4 / (basinRadius c * ‖z‖) := by
    norm_num [highPoint, norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg hr.le]
  have hs : ‖c‖ * basinRadius c ^ 2 ≤ 2 := by
    simpa only [scaledParameter, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr.le] using scaled_bound c
  refine ⟨he, ?_⟩
  rw [he]
  constructor
  · apply (le_div_iff₀ hdpos).mpr
    linarith
  · rw [div_pow, le_div_iff₀ (pow_pos hdpos 2)]
    calc
      _ = (2 * (‖c‖ * basinRadius c ^ 2)) * ‖z‖^2 := by ring
      _ ≤ 4 * 1 := mul_le_mul (by linarith [hs]) (pow_le_one₀ hzn.le hzlt.le)
        (sq_nonneg ‖z‖) (by norm_num)
      _ ≤ (4 : ℝ)^2 := by norm_num
  -- END PROOF

end LeanLibrary.ScaledDisk
