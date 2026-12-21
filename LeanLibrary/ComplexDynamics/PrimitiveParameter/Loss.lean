module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem simple_loss (K A C : ℝ) :
    Tendsto (fun t : ℝ => (((K*t)^2 - t^2) * A) * (C / t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  -- BEGIN PROOF
  have hcont : Continuous (fun t : ℝ => (K ^ 2 - 1) * t * A * C) :=
    ((continuous_const.mul continuous_id).mul continuous_const).mul continuous_const
  have hwithin : ContinuousWithinAt (fun t : ℝ => (K ^ 2 - 1) * t * A * C)
      (Ioi 0) 0 := hcont.continuousWithinAt
  have hlim : Tendsto (fun t : ℝ => (K ^ 2 - 1) * t * A * C)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using hwithin.tendsto
  refine hlim.congr' ?_
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hnear] with t ht
  field_simp [ht.ne']
  -- END PROOF

end LeanLibrary.PrimitiveParameter
