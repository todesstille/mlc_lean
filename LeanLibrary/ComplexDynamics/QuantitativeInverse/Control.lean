module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Defs

public section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

theorem make_control {v : ℂ → ℂ} (ha : AnalyticOnNhd ℂ v (ball 0 (1/2)))
    (hc : 1 ≤ ‖deriv v 0‖ ∧ ‖deriv v 0‖ ≤ 7/2)
    (hv : ∀ y ∈ closedBall (0 : ℂ) (1/4), ‖deriv v y - deriv v 0‖ ≤ 200000 * ‖y-0‖) :
    Controlled v radius := by
  -- BEGIN PROOF
  have hr : radius = (1 : ℝ) / 1000000 := rfl
  refine ⟨by rw [hr]; norm_num, ha.mono ?_, hc.1, hc.2, ?_⟩
  · intro y hy
    rw [mem_closedBall_zero_iff, hr] at hy
    rw [mem_ball_zero_iff]
    linarith
  · intro y hy
    rw [mem_closedBall_zero_iff, hr] at hy
    have hy' : y ∈ closedBall (0 : ℂ) (1/4) := by
      rw [mem_closedBall_zero_iff]
      linarith
    have hb := hv y hy'
    rw [sub_zero] at hb
    linarith
  -- END PROOF

end LeanLibrary.QuantitativeInverse
