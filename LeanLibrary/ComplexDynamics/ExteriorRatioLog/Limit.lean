module

public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Defs

public section

namespace LeanLibrary.ExteriorRatioLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait

theorem ratio_limit (a b : ℂ) :
    Tendsto (fun z => Complex.log (pointRatio a b z)) (Bornology.cobounded ℂ) (𝓝 0) := by
  -- BEGIN PROOF
  have hi : Tendsto (fun z : ℂ => (z - b)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded b)
  have he : Tendsto (fun z : ℂ => 1 + (b - a) * (z - b)⁻¹)
      (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℂ))).add ((tendsto_const_nhds (x := b - a)).mul hi)
  have hratio : Tendsto (pointRatio a b) (Bornology.cobounded ℂ) (𝓝 1) := by
    apply he.congr'
    filter_upwards [Bornology.eventually_ne_cobounded b] with z hz
    change 1 + (b - a) * (z - b)⁻¹ = (z - a) / (z - b)
    field_simp [sub_ne_zero.mpr hz]
    ring
  simpa only [Function.comp_def, Complex.log_one] using
    (continuousAt_clog one_mem_slitPlane).tendsto.comp hratio
  -- END PROOF

end LeanLibrary.ExteriorRatioLog
