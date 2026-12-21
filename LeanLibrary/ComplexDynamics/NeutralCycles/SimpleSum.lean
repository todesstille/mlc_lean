module

public import LeanLibrary.ComplexDynamics.NeutralCycles.Defs

public section

namespace LeanLibrary.NeutralCycles

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter LeanLibrary.PairedContraction

theorem sum_residue {a b : ℂ} {H G : ℂ → ℂ}
    (hh : Tendsto (fun w => (w-a) * H w) (𝓝[≠] a) (𝓝 1)) (hg : ContinuousAt G a) :
    Tendsto (fun w => (w-a) * (H w + b * G w)) (𝓝[≠] a) (𝓝 1) := by
  -- BEGIN PROOF
  have hcont : ContinuousAt (fun w => (w - a) * (b * G w)) a :=
    (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.mul hg)
  have hzero : (a - a) * (b * G a) = 0 := by rw [sub_self, zero_mul]
  have hlim : Tendsto (fun w => (w - a) * (b * G w)) (𝓝[≠] a) (𝓝 0) := by
    rw [← hzero]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [mul_add, add_zero] using hh.add hlim
  -- END PROOF

end LeanLibrary.NeutralCycles
