module

public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Defs

public section

namespace LeanLibrary.ExteriorRatioLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait

theorem near_ratio {W : Set ℂ} {b c : ℂ} (hc : c ∈ W)
    (hs : ∀ z ∈ Wᶜ, ‖pointRatio b c z - 1‖ < 1)
    (ht : Tendsto (fun z => Complex.log (pointRatio b c z)) (Bornology.cobounded ℂ) (𝓝 0)) :
    NormalRatio W b c := by
  -- BEGIN PROOF
  have hn : c ∉ Wᶜ := fun hz => hz hc
  obtain ⟨hl, he⟩ := wall_log hn hs
  exact ⟨_, hl, he, ht⟩
  -- END PROOF

end LeanLibrary.ExteriorRatioLog
