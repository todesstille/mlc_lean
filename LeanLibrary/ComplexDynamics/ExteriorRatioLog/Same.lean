module

public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Defs

public section

namespace LeanLibrary.ExteriorRatioLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait

theorem normal_self {W : Set ℂ} {a : ℂ} (ha : a ∈ W) : NormalRatio W a a := by
  -- BEGIN PROOF
  refine ⟨fun _ => 0, continuousOn_const, ?_, tendsto_const_nhds⟩
  intro z hz
  have hn : z ≠ a := fun h => hz (h.symm ▸ ha)
  rw [Complex.exp_zero, pointRatio, div_self (sub_ne_zero.mpr hn)]
  -- END PROOF

end LeanLibrary.ExteriorRatioLog
