module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Defs

public section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

theorem slope_variation {v : ℂ → ℂ} (ha : AnalyticOnNhd ℂ v (ball 0 (1/2)))
    (hb : ∀ z ∈ closedBall (0 : ℂ) (1/4), ‖deriv (deriv v) z‖ ≤ 200000)
    {x y : ℂ} (hx : x ∈ closedBall (0 : ℂ) (1/4)) (hy : y ∈ closedBall (0 : ℂ) (1/4)) :
    ‖deriv v y - deriv v x‖ ≤ 200000 * ‖y-x‖ := by
  -- BEGIN PROOF
  refine (convex_closedBall (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => ?_) hb hx hy
  exact (ha z (closedBall_subset_ball (by norm_num) hz)).deriv.differentiableAt
  -- END PROOF

end LeanLibrary.QuantitativeInverse
