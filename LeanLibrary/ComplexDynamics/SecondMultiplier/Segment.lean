module

public import LeanLibrary.ComplexDynamics.SecondMultiplier.Defs

public section

namespace LeanLibrary.SecondMultiplier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting

theorem endpoint_estimate {v : ℂ → ℂ} {x : ℂ} (ha : AnalyticOnNhd ℂ v (ball 0 (1/2))) (hx : ‖x‖ ≤ 1/4)
    (hv : ∀ z ∈ closedBall (0 : ℂ) ‖x‖, ‖deriv v z - deriv v x‖ ≤ 400000 * ‖x‖) :
    ‖x * deriv v x - v x + v 0‖ ≤ 400000 * ‖x‖^2 := by
  -- BEGIN PROOF
  let f (z : ℂ) := v z - deriv v x * z
  have hf (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ‖x‖) :
      HasDerivAt f (deriv v z - deriv v x) z := by
    have hz' : z ∈ ball (0 : ℂ) (1 / 2) :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (hx.trans_lt (by norm_num)))
    exact (ha z hz').differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const_mul (deriv v x))
  have hbound := (convex_closedBall (0 : ℂ) ‖x‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hf z hz).hasDerivWithinAt) hv (mem_closedBall_zero_iff.mpr le_rfl)
    (mem_closedBall_self (norm_nonneg x))
  have heq : f 0 - f x = x * deriv v x - v x + v 0 := by
    dsimp only [f]
    ring
  simpa only [heq, zero_sub, norm_neg, pow_two, mul_assoc] using hbound
  -- END PROOF

end LeanLibrary.SecondMultiplier
