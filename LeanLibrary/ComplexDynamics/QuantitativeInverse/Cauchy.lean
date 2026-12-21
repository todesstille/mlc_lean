module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Defs

public section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

theorem second_bound {v : ℂ → ℂ} (ha : AnalyticOnNhd ℂ v (ball 0 (1/2)))
    (hb : ∀ z ∈ ball (0 : ℂ) (1/2), ‖v z‖ ≤ 1296)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1/4)) : ‖deriv (deriv v) w‖ ≤ 200000 := by
  -- BEGIN PROOF
  have hin : closedBall w (1/8) ⊆ ball (0 : ℂ) (1/2) := by
    intro z hz
    have htri := dist_triangle z w (0 : ℂ)
    have hzw := mem_closedBall.mp hz
    have hw₀ := mem_closedBall.mp hw
    exact mem_ball.mpr (by linarith)
  have hc := ha.differentiableOn.diffContOnCl_ball hin
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by norm_num : (0 : ℝ) < 1/8) hc (C := 1296)
    (fun z hz ↦ hb z (hin (sphere_subset_closedBall hz)))
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one] at hbound
  exact hbound.trans (by norm_num)
  -- END PROOF

end LeanLibrary.QuantitativeInverse
