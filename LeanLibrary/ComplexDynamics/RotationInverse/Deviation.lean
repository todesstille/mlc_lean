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

theorem jet_deviation {b : ℂ → ℂ} {r : ℝ} (h : MinusJet b r)
    (hd : ∀ z ∈ closedBall (0 : ℂ) (r/4), ‖deriv (deriv b) z‖ ≤ 8000 / r)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (scaleR r)) :
    ‖deriv b z + 1‖ ≤ (8000/r) * ‖z‖ := by
  -- BEGIN PROOF
  have hs : scaleR r ≤ r/4 := by unfold scaleR; linarith [h.pos]
  have h0 : (0 : ℂ) ∈ closedBall 0 (r/4) := mem_closedBall_self (by positivity [h.pos])
  have ha (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) (r/4)) :
      DifferentiableAt ℂ (deriv b) x :=
    (h.analytic x (closedBall_subset_ball (by linarith [h.pos]) hx)).deriv.differentiableAt
  have he := (convex_closedBall (0 : ℂ) (r/4)).norm_image_sub_le_of_norm_deriv_le
    ha hd h0 (closedBall_subset_closedBall hs hz)
  simpa only [h.jet.deriv, sub_neg_eq_add, sub_zero] using he
  -- END PROOF

end LeanLibrary.RotationInverse
