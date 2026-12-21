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

theorem lift_inj {h : ℂ → ℂ} {a : ℂ} (hi : InjOn (twist h (turn a)) localDisk)
    (he : ∀ w ∈ liftDomain h a, tau a (fixedPt h a) (liftMap h a w) =
      twist h (turn a) (tau a (fixedPt h a) w)) :
    InjOn (liftMap h a) (liftDomain h a) := by
  -- BEGIN PROOF
  intro v hv w hw heq
  have ht := congrArg (tau a (fixedPt h a)) heq
  rw [he v hv, he w hw] at ht
  have hz : tau a (fixedPt h a) v = tau a (fixedPt h a) w := hi hv.2 hw.2 ht
  unfold liftMap at heq
  rw [hz] at heq
  exact add_right_cancel heq
  -- END PROOF

end LeanLibrary.CylinderLift
