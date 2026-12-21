module

public import LeanLibrary.ComplexDynamics.PoleAvoidance.Result

@[expose] public section
noncomputable section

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

def inner : Set ℂ := closedBall 0 (radius/8)
def cauchyBound : ℝ := 40000000000
def endBound : ℝ := 600 * cauchyBound

structure EndEstimates (h : ℂ → ℂ) (a w : ℂ) (C : ℝ) : Prop where
  top : ‖liftMap h a w - (w+1)‖ ≤ C * ‖tau a (fixedPt h a) w‖
  bottom : ‖liftMap h a w - w + beta h a / a‖ ≤ C * ‖tau a (fixedPt h a) w - fixedPt h a‖
  derivTop : ‖deriv (liftMap h a) w - 1‖ ≤ C * ‖tau a (fixedPt h a) w‖
  derivBottom : ‖deriv (liftMap h a) w - 1‖ ≤ C * ‖tau a (fixedPt h a) w - fixedPt h a‖

end LeanLibrary.LiftBounds
