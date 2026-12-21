module

public import LeanLibrary.ComplexDynamics.ExternalInfinity.Defs

public section

namespace LeanLibrary.ExternalInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries

theorem large_inverse {S : Set ℂ} (h : S ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ R : ℝ in atTop, ∀ w : ℂ, R < ‖w‖ → w ≠ 0 ∧ w⁻¹ ∈ S := by
  -- BEGIN PROOF
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [eventually_ge_atTop (ε⁻¹)] with R hR w hw
  have hlt : ε⁻¹ < ‖w‖ := hR.trans_lt hw
  have hn : 0 < ‖w‖ := (inv_pos.mpr hε).trans hlt
  refine ⟨norm_pos_iff.mp hn, hball (mem_ball_zero_iff.mpr ?_)⟩
  rw [norm_inv, ← inv_inv ε]
  exact inv_lt_inv₀ hn (inv_pos.mpr hε) |>.mpr hlt
  -- END PROOF

end LeanLibrary.ExternalInfinity
