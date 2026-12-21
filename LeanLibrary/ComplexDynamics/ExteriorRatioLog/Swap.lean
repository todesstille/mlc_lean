module

public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Defs

public section

namespace LeanLibrary.ExteriorRatioLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait

theorem normal_reverse {W : Set ℂ} {b c : ℂ} (h : NormalRatio W b c) :
    NormalRatio W c b := by
  -- BEGIN PROOF
  obtain ⟨L, hL, he, ht⟩ := h
  refine ⟨fun z => -L z, hL.neg, ?_, ?_⟩
  · intro z hz
    rw [Complex.exp_neg, he z hz, pointRatio, inv_div, pointRatio]
  · simpa only [neg_zero] using ht.neg
  -- END PROOF

end LeanLibrary.ExteriorRatioLog
