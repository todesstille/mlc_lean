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

theorem max_disk {f : ℂ → ℂ} {K : ℝ} (ha : AnalyticOnNhd ℂ f LeanLibrary.LiftBounds.inner)
    (hb : ∀ z ∈ sphere (0 : ℂ) circleR, ‖f z‖ ≤ K) {z : ℂ} (hz : z ∈ LeanLibrary.LiftBounds.inner) :
    ‖f z‖ ≤ K := by
  -- BEGIN PROOF
  have hr : 0 < circleR := by norm_num [circleR, radius]
  have hcl : closure (ball (0 : ℂ) circleR) = LeanLibrary.LiftBounds.inner :=
    closure_ball 0 hr.ne'
  have ha' : DifferentiableOn ℂ f (closure (ball (0 : ℂ) circleR)) := by
    rw [hcl]
    exact ha.differentiableOn
  apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball ha'.diffContOnCl
  · rw [frontier_ball 0 hr.ne']
    exact hb
  · rwa [hcl]
  -- END PROOF

end LeanLibrary.ProjectedComparison
