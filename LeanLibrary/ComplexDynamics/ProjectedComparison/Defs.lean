module

public import LeanLibrary.ComplexDynamics.ParameterIncrement.Result
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section
noncomputable section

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

def slopeCost (r : ℝ) : ℝ := 7680 / r
def projectedCost (r : ℝ) : ℝ := slopeCost r / circleR

structure Pair (h : ℂ → ℂ) (r : ℝ) (a b : ℂ) : Prop where
  range : ParamRange r
  base : h ∈ baseClass
  first : a ∈ closedBall (0 : ℂ) (r/2)
  last : b ∈ closedBall (0 : ℂ) (r/2)
  nonzero : a ≠ 0
  other : b ≠ 0

end LeanLibrary.ProjectedComparison
