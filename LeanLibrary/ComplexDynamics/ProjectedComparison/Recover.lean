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

theorem multiply_slope {f : ℂ → ℂ} {a b z : ℂ} {r : ℝ} (hz : f 0 = 0)
    (hs : ‖dslope f 0 z‖ ≤ (slopeCost r * ‖a-b‖) / circleR) :
    ‖f z‖ ≤ projectedCost r * ‖a-b‖ * ‖z‖ := by
  -- BEGIN PROOF
  have he : z * dslope f 0 z = f z := by
    simpa only [smul_eq_mul, hz, sub_zero] using sub_smul_dslope f 0 z
  rw [← he, norm_mul]
  calc
    ‖z‖ * ‖dslope f 0 z‖ ≤ ‖z‖ * ((slopeCost r * ‖a - b‖) / circleR) :=
      mul_le_mul_of_nonneg_left hs (norm_nonneg z)
    _ = projectedCost r * ‖a - b‖ * ‖z‖ := by unfold projectedCost; ring
  -- END PROOF

end LeanLibrary.ProjectedComparison
