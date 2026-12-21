module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem layer_limit (K A C : ℝ) :
    Tendsto (fun t : ℝ => (((t + K*t^2)^2 - t^2) * A) * (C / t^2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  -- BEGIN PROOF
  have hcont : Continuous (fun t : ℝ => (2 * K * t + K ^ 2 * t ^ 2) * A * C) := by
    fun_prop
  have hlim : Tendsto (fun t : ℝ => (2 * K * t + K ^ 2 * t ^ 2) * A * C)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have htne : t ≠ 0 := (show 0 < t from ht).ne'
  field_simp [htne]
  ring
  -- END PROOF

end LeanLibrary.MultiplierRegularity
