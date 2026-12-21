module

public import LeanLibrary.ComplexDynamics.AbelDistortion.Defs

public section

namespace LeanLibrary.AbelDistortion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem abel_regular {ψ : ℂ → ℂ} {w d : ℂ} {R : ℝ} (h : AbelDisk ψ w d R) :
    0 < R ∧ deriv ψ w ≠ 0 := by
  -- BEGIN PROOF
  have hr : 0 < R := by linarith [h.size]
  have ha := h.analytic w (mem_ball_self hr)
  exact ⟨hr, (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp
    ⟨ball w R, ball_mem_nhds _ hr, h.injective⟩⟩
  -- END PROOF

end LeanLibrary.AbelDistortion
