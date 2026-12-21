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

theorem increment_top {h : ℂ → ℂ} {a w : ℂ} (he : increment h a 0 = 1)
    (hb : ‖increment h a (tau a (fixedPt h a) w) - increment h a 0‖ ≤
      cauchyBound * ‖tau a (fixedPt h a) w - 0‖) (hc : cauchyBound ≤ endBound) :
    ‖liftMap h a w - (w+1)‖ ≤ endBound * ‖tau a (fixedPt h a) w‖ := by
  -- BEGIN PROOF
  rw [he, sub_zero] at hb
  rw [liftMap, add_sub_add_left_eq_sub]
  exact hb.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  -- END PROOF

end LeanLibrary.LiftBounds
