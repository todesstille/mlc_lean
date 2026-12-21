module

public import LeanLibrary.ComplexDynamics.CylinderLift.Defs

public section

namespace LeanLibrary.CylinderLift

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

theorem factor_lift {h : ℂ → ℂ} {a w : ℂ} (hi : Input h a) (hw : w ∈ liftDomain h a) :
    factor a (liftMap h a w) = factor a w / quotient h a (tau a (fixedPt h a) w) := by
  -- BEGIN PROOF
  have hn := (quotient_control hi hw.2).2.2.2
  have he := exp_increment hi.nonzero hn
  unfold factor liftMap
  rw [show -kappa * a * (w + increment h a (tau a (fixedPt h a) w)) =
    -kappa * a * w - kappa * a * increment h a (tau a (fixedPt h a) w) by ring,
    Complex.exp_sub, he]
  -- END PROOF

end LeanLibrary.CylinderLift
