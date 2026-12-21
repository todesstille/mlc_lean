module

public import LeanLibrary.ComplexDynamics.PeriodDrift.Defs

public section

namespace LeanLibrary.PeriodDrift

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

theorem same_height (a : ℝ) (n : ℕ) (w : ℂ) : (remote a n w).im = w.im := by
  -- BEGIN PROOF
  simp [remote, Complex.div_im]
  -- END PROOF

end LeanLibrary.PeriodDrift
