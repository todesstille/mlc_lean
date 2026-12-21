module

public import LeanLibrary.ComplexDynamics.ProjectedComparison.Defs

public section

namespace LeanLibrary.ProjectedComparison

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
open LeanLibrary.TwistedDomains LeanLibrary.CylinderProjection
open LeanLibrary.FixedPointFactor
open LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance
open LeanLibrary.LiftBounds
open LeanLibrary.ParameterIncrement

theorem param_deriv {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ f (ball 0 r)) (hb : ∀ a ∈ ball (0 : ℂ) r, ‖f a‖ ≤ 1920)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (r/2)) :
    ‖deriv f w‖ ≤ slopeCost r := by
  -- BEGIN PROOF
  have hin : closedBall w (r / 4) ⊆ ball (0 : ℂ) r := by
    intro z hz
    have htri := dist_triangle z w (0 : ℂ)
    have hzw := mem_closedBall.mp hz
    have hw₀ := mem_closedBall.mp hw
    exact mem_ball.mpr (by linarith)
  have hc := ha.differentiableOn.diffContOnCl_ball hin
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1
    (by positivity : 0 < r / 4) hc (C := 1920)
    (fun z hz ↦ hb z (hin (sphere_subset_closedBall hz)))
  rw [iteratedDeriv_one] at hbound
  refine hbound.trans ?_
  unfold slopeCost
  norm_num [div_div_eq_mul_div]
  -- END PROOF

end LeanLibrary.ProjectedComparison
