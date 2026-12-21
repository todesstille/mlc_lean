module

public import LeanLibrary.ComplexDynamics.ExternalContraction.Defs

public section

namespace LeanLibrary.ExternalContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants

theorem geometric_zero : Tendsto neighborBound atTop (𝓝 0) := by
  -- BEGIN PROOF
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 < 1)
  unfold neighborBound
  simpa only [mul_zero] using (tendsto_const_nhds (x := (8 : ℝ))).mul hp
  -- END PROOF

end LeanLibrary.ExternalContraction
