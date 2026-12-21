module

public import LeanLibrary.ComplexDynamics.ExteriorRatioLog.Defs

public section

namespace LeanLibrary.ExteriorRatioLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait

theorem small_pole_move {W : Set ℂ} {b : ℂ} (ho : IsOpen W) (hb : b ∈ W) :
    ∀ᶠ c in 𝓝[W] b, ∀ z ∈ Wᶜ, ‖pointRatio b c z - 1‖ < 1 := by
  -- BEGIN PROOF
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hb)
  have hc : ball b (δ / 4) ∈ 𝓝[W] b :=
    nhdsWithin_le_nhds (ball_mem_nhds b (by positivity))
  filter_upwards [hc] with c hc' z hz
  exact ratio_near_one hδ (mem_ball_self (by positivity)) hc' (fun h => hz (hball h))
  -- END PROOF

end LeanLibrary.ExteriorRatioLog
