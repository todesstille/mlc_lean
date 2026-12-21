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

theorem quarter_pair {h : ℂ → ℂ} {a w : ℂ} {δ : ℝ} (he : EndEstimates h a w endBound)
    (hc : 0 < endBound) (hd : endBound * δ ≤ 1/4) (ht : ‖tau a (fixedPt h a) w‖ < δ) :
    ‖liftMap h a w - (w+1)‖ ≤ 1/4 ∧ ‖deriv (liftMap h a) w - 1‖ ≤ 1/4 := by
  -- BEGIN PROOF
  have ht' := (mul_le_mul_of_nonneg_left ht.le hc.le).trans hd
  exact ⟨he.top.trans ht', he.derivTop.trans ht'⟩
  -- END PROOF

end LeanLibrary.LiftBounds
