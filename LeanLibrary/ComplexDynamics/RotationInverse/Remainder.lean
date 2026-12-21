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

theorem jet_value {b : ℂ → ℂ} {r : ℝ} (h : MinusJet b r)
    (hd : ∀ z ∈ closedBall (0 : ℂ) (scaleR r), ‖deriv b z + 1‖ ≤ (8000/r) * ‖z‖)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (scaleR r)) :
    ‖b z + z‖ ≤ (8000/r) * ‖z‖ ^ 2 := by
  -- BEGIN PROOF
  have hz' := mem_ball_zero_iff.mp hz
  have hs : scaleR r < r := by unfold scaleR; linarith [h.pos]
  have hsub : closedBall (0 : ℂ) ‖z‖ ⊆ closedBall 0 (scaleR r) :=
    closedBall_subset_closedBall hz'.le
  have ha (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) ‖z‖) :
      HasDerivWithinAt (fun y => b y + y) (deriv b x + 1) (closedBall 0 ‖z‖) x := by
    have hb' := (h.analytic x (closedBall_subset_ball hs (hsub hx))).differentiableAt.hasDerivAt
    exact (hb'.fun_add (hasDerivAt_id' x)).hasDerivWithinAt
  have hb (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) ‖z‖) :
      ‖deriv b x + 1‖ ≤ (8000/r) * ‖z‖ :=
    (hd x (hsub hx)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (by positivity [h.pos]))
  have he := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    ha hb (mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
  simpa only [h.zero, add_zero, sub_zero, mul_assoc, ← pow_two] using he
  -- END PROOF

end LeanLibrary.RotationInverse
