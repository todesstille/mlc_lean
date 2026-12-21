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

theorem param_chord {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (ha : AnalyticOnNhd ℂ f (ball 0 r))
    (hd : ∀ w ∈ closedBall (0 : ℂ) (r/2), ‖deriv f w‖ ≤ slopeCost r)
    {a b : ℂ} (hx : a ∈ closedBall (0 : ℂ) (r/2)) (hy : b ∈ closedBall (0 : ℂ) (r/2)) :
    ‖f a - f b‖ ≤ slopeCost r * ‖a-b‖ := by
  -- BEGIN PROOF
  have hsub : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r :=
    closedBall_subset_ball (by linarith)
  exact (convex_closedBall (0 : ℂ) (r / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (ha z (hsub hz)).differentiableAt) hd hy hx
  -- END PROOF

end LeanLibrary.ProjectedComparison
