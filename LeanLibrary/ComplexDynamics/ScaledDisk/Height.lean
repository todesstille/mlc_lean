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

theorem pole_target {c z : ℂ} (hz : z ∈ puncturedBall)
    (he : ‖highPoint c (fun _ => 4) z‖ = 4/(basinRadius c * ‖z‖)) :
    targetHeight c z ≤ Real.log (‖highPoint c (fun _ => 4) z‖/2) := by
  -- BEGIN PROOF
  have hr : basinRadius c ≠ 0 := (basin_range c).1.ne'
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hz.2 (Set.mem_singleton_iff.mpr h))
  rw [he, show 4 / (basinRadius c * ‖z‖) / 2 = 2 / (basinRadius c * ‖z‖) by ring,
    Real.log_div two_ne_zero (mul_ne_zero hr hn), Real.log_mul hr hn, basinRadius, Real.log_exp,
    targetHeight]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  -- END PROOF

end LeanLibrary.ScaledDisk
