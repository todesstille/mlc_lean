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

theorem tau_equation {a s w : ℂ} (hw : w ∈ regularSet a) :
    tau a s w * (1-factor a w) = s := by
  -- BEGIN PROOF
  have hw' : factor a w ≠ 1 := hw
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hw'.symm)
  -- END PROOF

end LeanLibrary.CylinderLift
