module

public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Defs

public section

namespace LeanLibrary.QuadraticDisplacement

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

theorem displacement_period {a : ℂ} (ha : a ≠ 0) (w : ℂ) (n : ℤ) :
    displacement a (w + n/a) = displacement a w ∧
    tau a (fixedPt Qzero a) (w + n/a) = tau a (fixedPt Qzero a) w := by
  -- BEGIN PROOF
  have hf : factor a (w + n/a) = factor a w := (factor_eq ha).mpr ⟨n, rfl⟩
  have ht : tau a (fixedPt Qzero a) (w + n/a) = tau a (fixedPt Qzero a) w := by
    rw [tau, tau, hf]
  refine ⟨?_, ht⟩
  simp only [displacement, liftMap, add_sub_cancel_left, ht]
  -- END PROOF

end LeanLibrary.QuadraticDisplacement
