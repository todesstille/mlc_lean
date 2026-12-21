module

public import LeanLibrary.ComplexDynamics.ProjectedComparison.Cauchy
public import LeanLibrary.ComplexDynamics.ProjectedComparison.Chord
public import LeanLibrary.ComplexDynamics.ProjectedComparison.Pair
public import LeanLibrary.ComplexDynamics.ProjectedComparison.Sphere
public import LeanLibrary.ComplexDynamics.ProjectedComparison.Maximum
public import LeanLibrary.ComplexDynamics.ProjectedComparison.Interior
public import LeanLibrary.ComplexDynamics.ProjectedComparison.Recover
public import LeanLibrary.ComplexDynamics.ProjectedComparison.Vertical
public import LeanLibrary.ComplexDynamics.ProjectedComparison.Combine
public import LeanLibrary.ComplexDynamics.ProjectedComparison.Aligned

public section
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

variable {r : ℝ} {h : ℂ → ℂ} {a b w v z : ℂ}

theorem parameter_circle (hp : Pair h r a b) (hz : z ∈ sphere (0 : ℂ) circleR) :
    ‖increment h a z - increment h b z‖ ≤ slopeCost r * ‖a-b‖ := by
  obtain ⟨ha,hb⟩ := continued_data hp.range hp.base hz
  have he := param_chord hp.range.pos ha
    (fun _ hw => param_deriv hp.range.pos ha hb hw) hp.first hp.last
  rwa [continued_eq (log_zero hp.base z) hp.nonzero,
    continued_eq (log_zero hp.base z) hp.other] at he

theorem parameter_inside (hp : Pair h r a b) (hz : z ∈ LeanLibrary.LiftBounds.inner) :
    ‖increment h a z - increment h b z‖ ≤ projectedCost r * ‖a-b‖ * ‖z‖ := by
  obtain ⟨hi,hj⟩ := pair_inputs hp
  let f := fun t => increment h a t - increment h b t
  have hf : AnalyticOnNhd ℂ f localDisk := fun _ hx =>
    (increment_analytic hi _ hx).sub (increment_analytic hj _ hx)
  have he : f 0 = 0 := by simp [f,(increment_ends hi).1,(increment_ends hj).1]
  exact multiply_slope he (max_disk (slope_inside hf)
    (fun _ hw => sphere_slope he (fun _ ht => parameter_circle hp ht) hw) hz)

theorem projected_comparison (hp : Pair h r a b)
    (hw : tau a (fixedPt h a) w ∈ LeanLibrary.LiftBounds.inner) (hv : tau b (fixedPt h b) v ∈ LeanLibrary.LiftBounds.inner) :
    ‖(liftMap h a w - w) - (liftMap h b v - v)‖ ≤
      projectedCost r * ‖a-b‖ * ‖tau a (fixedPt h a) w‖ +
      cauchyBound * ‖tau a (fixedPt h a) w - tau b (fixedPt h b) v‖ :=
  two_costs (parameter_inside hp hw) (phase_chord (pair_inputs hp).2 hw hv)

theorem matched_projection (hp : Pair h r a b)
    (hw : tau a (fixedPt h a) w ∈ LeanLibrary.LiftBounds.inner)
    (he : tau a (fixedPt h a) w = tau b (fixedPt h b) v) :
    ‖(liftMap h a w - w) - (liftMap h b v - v)‖ ≤
      projectedCost r * ‖a-b‖ * ‖tau a (fixedPt h a) w‖ :=
  aligned_cost he (projected_comparison hp hw (he ▸ hw))

end LeanLibrary.ProjectedComparison
