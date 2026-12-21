module

public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Defs

public section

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

theorem half_height (a : ℝ) (w : ℂ) : (halfShift a w).im = w.im := by
  -- BEGIN PROOF
  simp [halfShift, Complex.div_im]
  -- END PROOF

end LeanLibrary.FixedCoordinateComparison
