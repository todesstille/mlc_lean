module

public import LeanLibrary.ComplexDynamics.GreenError.Defs

public section

namespace LeanLibrary.GreenError

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight

theorem log_step_upper (c z : ℂ) : logSize (quadraticMap c z) + logCost c ≤
    2 * (logSize z + logCost c) := by
  -- BEGIN PROOF
  let M := max 1 ‖z‖
  have hM : 1 ≤ M := le_max_left _ _
  have hMs : 1 ≤ M^2 := by nlinarith [sq_nonneg (M - 1)]
  have hz : ‖z‖^2 ≤ M^2 := pow_le_pow_left₀ (norm_nonneg z) (le_max_right _ _) 2
  have hc : ‖c‖ ≤ ‖c‖ * M^2 := le_mul_of_one_le_right (norm_nonneg c) hMs
  have hstep := norm_add_le (z^2) c
  rw [norm_pow] at hstep
  have hb : max 1 ‖quadraticMap c z‖ ≤ (2 + ‖c‖) * M^2 := by
    rw [quadraticMap_def]
    refine max_le ?_ ?_
    · nlinarith [mul_nonneg (norm_nonneg c) (sq_nonneg M)]
    · nlinarith
  have hlog := Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 ‖quadraticMap c z‖)) hb
  rw [Real.log_mul (by positivity) (by linarith : M^2 ≠ 0), Real.log_pow] at hlog
  change Real.log (max 1 ‖quadraticMap c z‖) + logCost c ≤ 2 * (Real.log M + logCost c)
  unfold logCost
  norm_num at hlog
  linarith
  -- END PROOF

end LeanLibrary.GreenError
