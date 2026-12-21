module

public import LeanLibrary.ComplexDynamics.PeriodDrift.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.FixedCoordinateComparison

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
open LeanLibrary.QuadraticDisplacement
open LeanLibrary.PeriodDrift

structure Valid (D a : ℝ) (w : ℂ) : Prop where
  exterior : w ∈ theta a D
  domain : w ∈ liftDomain Qzero a
  size : ‖tau a (fixedPt Qzero a) w‖ < 1

def Violation (D C ε b t : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < b ∧ b-a < ε ∧ ∃ w : ℂ, w.im = t ∧
    Valid D a w ∧ Valid D b w ∧
    C * ‖(a : ℂ) - b‖ < ‖liftMap Qzero a w - liftMap Qzero b w‖ ∧
    C * ‖(a : ℂ) - b‖ * ‖tau a (fixedPt Qzero a) w‖ <
      ‖liftMap Qzero a w - liftMap Qzero b w‖

end LeanLibrary.FixedCoordinateComparison
