module

public import LeanLibrary.ComplexDynamics.RepellingClock.Result
public import LeanLibrary.ComplexDynamics.PetalMotion.Result
public import LeanLibrary.ComplexDynamics.PetalLimit.Result

/-! Identification of the two normalizations of the incoming quadratic clock. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadraticClock

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.HyperbolicComponents
open LeanLibrary.MarkedProjection

variable {f Z : ℂ → ℂ} {z w x : ℂ} {r : ℝ} {n : ℕ}

theorem slope_bound {M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall z r))
    (hb : ∀ u ∈ closedBall z r, ‖f u‖ ≤ M)
    (hw : w ∈ ball z (r/2)) :
    ∀ u ∈ closedBall z r, ‖dslope f w u‖ ≤ 4*M/r := by
  intro u hu
  have ha := hf.dslope w
  apply norm_le_of_forall_mem_frontier_norm_le (U := closedBall z r) isBounded_closedBall
    (DifferentiableOn.diffContOnCl (by rw [isClosed_closedBall.closure_eq];exact ha.differentiableOn))
    _ (subset_closure hu)
  rw [frontier_closedBall _ hr.ne']
  intro y hy
  have hw' := mem_ball.mp hw
  have hy' := mem_sphere.mp hy
  have h₂ : r/2 < ‖y-w‖ := by
    rw [← dist_eq_norm];linarith [dist_triangle y w z]
  have hn := (half_pos hr).trans h₂
  have h₃ : ‖f y-f w‖ ≤ 2*M := by
    linarith [norm_sub_le (f y) (f w),hb y (sphere_subset_closedBall hy),
      hb w (mem_closedBall.mpr (by linarith))]
  rw [dslope_of_ne _ (sub_ne_zero.mp (norm_pos_iff.mp hn)),slope_def_field,
    norm_div,div_le_div_iff₀ hn hr]
  nlinarith

theorem slope_difference {M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall z r))
    (hb : ∀ u ∈ closedBall z r, ‖f u‖ ≤ M*r)
    (hw : w ∈ ball z (r/2)) (hx : x ∈ closedBall z r) :
    ‖dslope f z x - dslope f z w‖ ≤ 16*M/r * ‖x-w‖ := by
  have hs := slope_bound hr (mul_nonneg hM hr.le) hf hb (mem_ball_self (half_pos hr))
  rw [show 4*(M*r)/r = 4*M by field_simp] at hs
  have hu := slope_bound hr (by positivity) (hf.dslope z) hs hw _ hx
  rw [← LeanLibrary.MovingMark.dslope_identity, norm_mul]
  rw [show 16*M = 4*(4*M) by ring]
  exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

end LeanLibrary.QuadraticClock
