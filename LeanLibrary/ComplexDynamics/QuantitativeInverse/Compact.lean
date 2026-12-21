module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Defs

public section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

theorem closure_bound {v : ℂ → ℂ} {r : ℝ} (h : Controlled v r) (hs : Secants v r) :
    closure (v '' ball (0 : ℂ) r) ∩ ball (v 0) (r/2) ⊆ v '' ball (0 : ℂ) r := by
  -- BEGIN PROOF
  have hc : IsClosed (v '' closedBall (0 : ℂ) r) :=
    (isCompact_closedBall (0 : ℂ) r |>.image_of_continuousOn h.analytic.continuousOn).isClosed
  have hsub : closure (v '' ball (0 : ℂ) r) ⊆ v '' closedBall (0 : ℂ) r :=
    closure_minimal (image_mono ball_subset_closedBall) hc
  intro w hw
  obtain ⟨x, hx, rfl⟩ := hsub hw.1
  have h0 : (0 : ℂ) ∈ closedBall 0 r := mem_closedBall_self h.pos.le
  have hlow := (hs 0 h0 x hx).1
  rw [sub_zero] at hlow
  have hw' : ‖v x - v 0‖ < r/2 := by
    simpa only [mem_ball, dist_eq_norm] using hw.2
  refine ⟨x, mem_ball_zero_iff.mpr ?_, rfl⟩
  linarith [h.pos]
  -- END PROOF

end LeanLibrary.QuantitativeInverse
