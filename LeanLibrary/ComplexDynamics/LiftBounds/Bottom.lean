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

theorem increment_bottom {h : ℂ → ℂ} {a w : ℂ} (he : increment h a (fixedPt h a) = -beta h a / a)
    (hb : ‖increment h a (tau a (fixedPt h a) w) - increment h a (fixedPt h a)‖ ≤
      cauchyBound * ‖tau a (fixedPt h a) w - fixedPt h a‖) (hc : cauchyBound ≤ endBound) :
    ‖liftMap h a w - w + beta h a / a‖ ≤ endBound * ‖tau a (fixedPt h a) w - fixedPt h a‖ := by
  -- BEGIN PROOF
  rw [he, neg_div, sub_neg_eq_add] at hb
  rw [liftMap, add_sub_cancel_left]
  exact hb.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  -- END PROOF

end LeanLibrary.LiftBounds
