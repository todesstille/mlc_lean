module

public import LeanLibrary.ComplexDynamics.MovingFlight.Result

/-! Analytic continuation in a second variable from accumulating evaluations. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SampleContinuation

open Complex Function Set Filter Metric Topology
variable {F : ℂ → ℂ → ℂ} {f : ℂ → ℂ} {S V : Set ℂ}
variable {p x z w : ℂ} {M r : ℝ}

/-- Residual for evaluation at x after extracting the value at w. -/
def residual (f : ℂ → ℂ) (w x z : ℂ) := (x-w) * dslope f w z

theorem residual_value (f : ℂ → ℂ) (w x : ℂ) : residual f w x x = f x - f w :=
  sub_smul_dslope f w x

theorem residual_analytic (hf : AnalyticOnNhd ℂ f V) (w x : ℂ) :
    AnalyticOnNhd ℂ (residual f w x) V :=
  fun _ hz => analyticAt_const.fun_mul ((hf _ hz).dslope _)

theorem residual_bound (hr : 0 < r) (hM : 0 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall z r))
    (hb : ∀ u ∈ closedBall z r, ‖f u‖ ≤ M)
    (hw : w ∈ ball z (r/16)) (hx : x ∈ ball z (r/16)) :
    ∀ u ∈ closedBall z r, ‖residual f w x u‖ ≤ M/2 := by
  intro u hu
  have ha := residual_analytic hf w x
  apply norm_le_of_forall_mem_frontier_norm_le (U := closedBall z r) isBounded_closedBall
    (DifferentiableOn.diffContOnCl (by rw [isClosed_closedBall.closure_eq];exact ha.differentiableOn))
    _ (subset_closure hu)
  rw [frontier_closedBall _ hr.ne']
  intro y hy
  have hw' := mem_ball.mp hw
  have hx' := mem_ball.mp hx
  have hy' := mem_sphere.mp hy
  have h₁ : ‖x-w‖ ≤ r/8 := by
    rw [← dist_eq_norm];linarith [dist_triangle_right x w z]
  have h₂ : r/2 < ‖y-w‖ := by
    rw [← dist_eq_norm];linarith [dist_triangle y w z]
  have hn := (half_pos hr).trans h₂
  have h₃ : ‖f y-f w‖ ≤ 2*M := by
    linarith [norm_sub_le (f y) (f w),hb y (sphere_subset_closedBall hy),
      hb w (mem_closedBall.mpr (by linarith))]
  rw [residual,dslope_of_ne _ (sub_ne_zero.mp (norm_pos_iff.mp hn)),slope_def_field,
    norm_mul,norm_div,← mul_div_assoc,div_le_iff₀ hn]
  calc
    _ ≤ r/8 * (2*M) := mul_le_mul h₁ h₃ (norm_nonneg _) (by positivity)
    _ = M/2 * (r/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂.le (by positivity)

end LeanLibrary.SampleContinuation
