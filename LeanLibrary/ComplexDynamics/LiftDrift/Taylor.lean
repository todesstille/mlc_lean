module

public import LeanLibrary.ComplexDynamics.LiftSeam.Result

/-! Uniform quadratic remainder for the increment on the base disk. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftDrift

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

def slopeBound : ℝ := 10^18

theorem increment_deriv_change (hi : Input h a) (hz : ‖z‖ ≤ radius/16) :
    ‖deriv (increment h a) z - deriv (increment h a) 0‖ ≤ slopeBound*‖z‖ := by
  have ha := (increment_analytic hi).mono inner_subset.1
  have hb (v : ℂ) (hv : v ∈ LiftBounds.inner) : ‖deriv (increment h a) v‖ ≤ cauchyBound :=
    derivative_bound (increment_analytic hi) (fun _ hx => increment_bounded hi hx) hv
  have hs : closedBall (0:ℂ) (radius/16) ⊆ LiftBounds.inner := closedBall_subset_closedBall (by norm_num [radius])
  have hd (w : ℂ) (hw : w ∈ closedBall (0:ℂ) (radius/16)) :
      ‖deriv (deriv (increment h a)) w‖ ≤ slopeBound := by
    have hu : closedBall w (radius/16) ⊆ LiftBounds.inner := by
      intro v hv
      apply mem_closedBall.mpr
      linarith [dist_triangle v w 0,mem_closedBall.mp hv,mem_closedBall.mp hw]
    exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num [radius] : 0 < radius/16)
      (ha.deriv.differentiableOn.diffContOnCl_ball hu)
      (fun v hv => hb v (hu (sphere_subset_closedBall hv)))).trans
        (by norm_num [radius,cauchyBound,slopeBound])
  simpa only [sub_zero] using (convex_closedBall (0:ℂ) (radius/16)).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (ha.deriv v (hs hv)).differentiableAt) hd
    (mem_closedBall_self (by norm_num [radius])) (mem_closedBall_zero_iff.mpr hz)

theorem increment_remainder (hi : Input h a) (hz : ‖z‖ ≤ radius/16) :
    ‖increment h a z - 1 - deriv (increment h a) 0*z‖ ≤ slopeBound*‖z‖^2 := by
  let f := increment h a
  let g := fun w => f w - deriv f 0*w
  have hs : closedBall (0:ℂ) ‖z‖ ⊆ localDisk :=
    closedBall_subset_ball (by norm_num [radius] at hz ⊢; linarith)
  have he (v : ℂ) (hv : v ∈ closedBall (0:ℂ) ‖z‖) :
      HasDerivAt g (deriv f v - deriv f 0) v :=
    (increment_analytic hi _ (hs hv)).differentiableAt.hasDerivAt.fun_sub
      (hasDerivAt_const_mul (deriv f 0))
  have hd (v : ℂ) (hv : v ∈ closedBall (0:ℂ) ‖z‖) :
      ‖deriv f v - deriv f 0‖ ≤ slopeBound*‖z‖ := by
    have hv' := mem_closedBall_zero_iff.mp hv
    exact (increment_deriv_change hi (hv'.trans hz)).trans
      (mul_le_mul_of_nonneg_left hv' (by norm_num [slopeBound]))
  have hu := (convex_closedBall (0:ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (he v hv).hasDerivWithinAt) hd (mem_closedBall_self (norm_nonneg _))
    (mem_closedBall_zero_iff.mpr (le_refl ‖z‖))
  simpa only [g,f,(increment_ends hi).1,mul_zero,sub_zero,sub_right_comm (increment h a z) 1,
    sq,← mul_assoc] using hu

end LeanLibrary.LiftDrift
