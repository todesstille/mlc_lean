module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Defs

public section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

theorem linear_error {v : ℂ → ℂ} {r : ℝ} (h : Controlled v r)
    {x y : ℂ} (hx : x ∈ closedBall (0 : ℂ) r) (hy : y ∈ closedBall (0 : ℂ) r) :
    ‖(v y - v x) - deriv v 0 * (y-x)‖ ≤ 1/4 * ‖y-x‖ := by
  -- BEGIN PROOF
  let f (z : ℂ) := v z - deriv v 0 * z
  have hf (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
      HasDerivAt f (deriv v z - deriv v 0) z :=
    (h.analytic z hz).differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const_mul (deriv v 0))
  have heq : (v y - v x) - deriv v 0 * (y - x) = f y - f x := by
    dsimp only [f]
    ring
  rw [heq]
  exact (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hf z hz).hasDerivWithinAt) h.variation hx hy
  -- END PROOF

end LeanLibrary.QuantitativeInverse
