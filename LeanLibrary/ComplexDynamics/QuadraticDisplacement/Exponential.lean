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

theorem exp_displacement {a w : ℂ} (hi : Input Qzero a) (hw : w ∈ liftDomain Qzero a) :
    Complex.exp (kappa * a * displacement a w) =
      quotient Qzero a (tau a (fixedPt Qzero a) w) := by
  -- BEGIN PROOF
  rw [displacement, liftMap, add_sub_cancel_left]
  exact exp_increment hi.nonzero (quotient_control hi hw.2).2.2.2
  -- END PROOF

end LeanLibrary.QuadraticDisplacement
