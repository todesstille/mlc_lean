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

theorem sphere_slope {f : ℂ → ℂ} {K : ℝ} (hz : f 0 = 0)
    (hb : ∀ z ∈ sphere (0 : ℂ) circleR, ‖f z‖ ≤ K)
    {z : ℂ} (hw : z ∈ sphere (0 : ℂ) circleR) :
    ‖dslope f 0 z‖ ≤ K / circleR := by
  -- BEGIN PROOF
  have hr : 0 < circleR := by norm_num [circleR, radius]
  have hn : ‖z‖ = circleR := by simpa only [mem_sphere, dist_zero_right] using hw
  have hne : z ≠ 0 := norm_pos_iff.mp (by rwa [hn])
  rw [dslope_of_ne _ hne, slope_def_field, hz, sub_zero, sub_zero, norm_div, hn]
  exact div_le_div_of_nonneg_right (hb z hw) hr.le
  -- END PROOF

end LeanLibrary.ProjectedComparison
