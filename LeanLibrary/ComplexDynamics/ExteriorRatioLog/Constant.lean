module

public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Defs

public section

namespace LeanLibrary.ExteriorRatioLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait

theorem relative_constant {P : ℂ → Prop} {W : Set ℂ} {a b : ℂ} (hw : IsPreconnected W)
    (hl : ∀ c ∈ W, ∀ᶠ d in 𝓝[W] c, P c ↔ P d)
    (ha : a ∈ W) (hb : b ∈ W) (hp : P a) : P b := by
  -- BEGIN PROOF
  have hc := clopen_on_subtype (P := P) (S := W) (local_on_subtype hl)
  exact (constant_on_subtype hw hc ha hb).mp hp
  -- END PROOF

end LeanLibrary.ExteriorRatioLog
