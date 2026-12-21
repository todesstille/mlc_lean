module

public import LeanLibrary.ComplexDynamics.RotationInverse.Defs

public section

namespace LeanLibrary.RotationInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation

theorem jet_second {b : ℂ → ℂ} {r : ℝ} (h : MinusJet b r)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (r/4)) :
    ‖deriv (deriv b) w‖ ≤ 8000 / r := by
  -- BEGIN PROOF
  have hin : closedBall w (r / 4) ⊆ ball (0 : ℂ) r := by
    intro z hz
    have htri := dist_triangle z w (0 : ℂ)
    have hzw := mem_closedBall.mp hz
    have hw₀ := mem_closedBall.mp hw
    exact mem_ball.mpr (by linarith [h.pos])
  have hc := h.analytic.differentiableOn.diffContOnCl_ball hin
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by linarith [h.pos] : 0 < r / 4) hc (C := 240 * r) (fun z hz ↦ by
      have hz' := hin (sphere_subset_closedBall hz)
      have hn : ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using hz'
      exact (h.bound z hz').trans (by linarith))
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one] at hbound
  refine hbound.trans ?_
  norm_num
  field_simp [h.pos]
  norm_num
  -- END PROOF

end LeanLibrary.RotationInverse
