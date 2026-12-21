module

public import LeanLibrary.ComplexDynamics.LiftBounds.Defs

public section

namespace LeanLibrary.LiftBounds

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

theorem inner_lipschitz {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g localDisk)
    (hs : inner ⊆ localDisk) (hd : ∀ z ∈ inner, ‖deriv g z‖ ≤ cauchyBound)
    {x y : ℂ} (hx : x ∈ inner) (hy : y ∈ inner) :
    ‖g y - g x‖ ≤ cauchyBound * ‖y-x‖ := by
  -- BEGIN PROOF
  have hconv : Convex ℝ inner := convex_closedBall (0 : ℂ) (radius / 8)
  exact hconv.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (ha z (hs hz)).differentiableAt) hd hx hy
  -- END PROOF

end LeanLibrary.LiftBounds
