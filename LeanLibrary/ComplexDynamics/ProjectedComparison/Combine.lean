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

theorem two_costs {h : ℂ → ℂ} {a b w v : ℂ} {A B : ℝ}
    (hp : ‖increment h a (tau a (fixedPt h a) w) - increment h b (tau a (fixedPt h a) w)‖ ≤ A)
    (hz : ‖increment h b (tau a (fixedPt h a) w) - increment h b (tau b (fixedPt h b) v)‖ ≤ B) :
    ‖(liftMap h a w - w) - (liftMap h b v - v)‖ ≤ A + B := by
  -- BEGIN PROOF
  simp only [liftMap, add_sub_cancel_left]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (increment h b (tau a (fixedPt h a) w)) _).trans (add_le_add hp hz)
  -- END PROOF

end LeanLibrary.ProjectedComparison
