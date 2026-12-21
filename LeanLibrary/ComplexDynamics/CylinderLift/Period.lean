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

theorem lift_period {h : ℂ → ℂ} {a : ℂ} (hi : Input h a) (w : ℂ) :
    liftMap h a (w + a⁻¹) = liftMap h a w + a⁻¹ := by
  -- BEGIN PROOF
  unfold liftMap
  rw [CylinderProjection.period hi.nonzero]
  exact add_right_comm _ _ _
  -- END PROOF

end LeanLibrary.CylinderLift
