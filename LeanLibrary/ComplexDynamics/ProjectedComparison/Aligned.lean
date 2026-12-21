module

public import LeanLibrary.ComplexDynamics.ProjectedComparison.Defs

public section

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

theorem aligned_cost {x y u v : ℂ} {L C : ℝ} (he : x = y) (hb : ‖u-v‖ ≤ L + C * ‖x-y‖) :
    ‖u-v‖ ≤ L := by
  -- BEGIN PROOF
  simpa only [he, sub_self, norm_zero, mul_zero, add_zero] using hb
  -- END PROOF

end LeanLibrary.ProjectedComparison
