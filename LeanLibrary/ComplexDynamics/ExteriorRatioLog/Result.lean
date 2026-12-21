module

public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Limit
public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Local
public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Step
public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Swap
public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Add
public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Same
public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Constant

public section
noncomputable section

namespace LeanLibrary.ExteriorRatioLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait

theorem exterior_ratio_log {W : Set ℂ} {a b : ℂ} (ho : IsOpen W) (hw : IsPreconnected W)
    (ha : a ∈ W) (hb : b ∈ W) : NormalRatio W a b := by
  refine relative_constant (P := NormalRatio W a) hw ?_ ha hb (normal_self ha)
  intro c hc
  filter_upwards [small_pole_move ho hc,self_mem_nhdsWithin] with d hd hd'
  have h := near_ratio hd' hd (ratio_limit c d)
  exact ⟨fun k => normal_compose hc k h, fun k => normal_compose hd' k (normal_reverse h)⟩

end LeanLibrary.ExteriorRatioLog
