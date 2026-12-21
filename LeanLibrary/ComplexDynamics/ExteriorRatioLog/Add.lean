module

public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Defs

public section

namespace LeanLibrary.ExteriorRatioLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait

theorem normal_compose {W : Set ℂ} {a b c : ℂ} (hb : b ∈ W) (h : NormalRatio W a b)
    (k : NormalRatio W b c) : NormalRatio W a c := by
  -- BEGIN PROOF
  obtain ⟨L, hL, heL, htL⟩ := h
  obtain ⟨M, hM, heM, htM⟩ := k
  refine ⟨fun z => L z + M z, hL.add hM, ?_, ?_⟩
  · intro z hz
    have hn : z - b ≠ 0 := sub_ne_zero.mpr fun hzb => hz (hzb ▸ hb)
    rw [Complex.exp_add, heL z hz, heM z hz]
    exact div_mul_div_cancel₀ hn
  · rw [← zero_add (0 : ℂ)]
    exact htL.add htM
  -- END PROOF

end LeanLibrary.ExteriorRatioLog
