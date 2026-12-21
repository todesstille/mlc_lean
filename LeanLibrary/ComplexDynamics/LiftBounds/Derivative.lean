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

theorem lift_derivative {h : ℂ → ℂ} {a w : ℂ} (hi : Input h a) (hw : w ∈ liftDomain h a) :
    deriv (liftMap h a) w - 1 =
      deriv (increment h a) (tau a (fixedPt h a) w) *
        (kappa*a/fixedPt h a * tau a (fixedPt h a) w *
          (fixedPt h a - tau a (fixedPt h a) w)) := by
  -- BEGIN PROOF
  have hi' := (increment_analytic hi _ hw.2).differentiableAt.hasDerivAt
  have ht := tau_derivative (fixed_location hi).1 hw.1
  have hd := ((hasDerivAt_id' w).fun_add (hi'.comp w ht)).deriv
  simp only [Function.comp_apply] at hd
  unfold liftMap
  rw [hd, add_sub_cancel_left]
  -- END PROOF

end LeanLibrary.LiftBounds
