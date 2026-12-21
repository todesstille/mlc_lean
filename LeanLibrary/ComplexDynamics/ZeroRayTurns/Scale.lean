module

public import LeanLibrary.ComplexDynamics.BackwardTurns.Result

/-! Part I §4. Uniform turns on the actual zero ray. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ZeroRayTurns

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns

open LeanLibrary.DynamicalRays LeanLibrary.ZeroRayLanding LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants
variable {G : ℂ → ℂ} {s X : ℝ}

theorem size {c : ℂ} (h : ExternalSeries c G) (hu : ‖u‖ = 1) (hs : 0 < s) :
    Real.exp s-5 ≤ ‖dynRay G u s‖ ∧ ‖dynRay G u s‖ ≤ 4*Real.exp s := by
  let z := radiusPoint u s
  have hz : z ∈ ball (0:ℂ) 1 := (ray_arg hu hs).1.1
  have he : ‖z‖ = (Real.exp s)⁻¹ := by
    unfold z
    rw [radiusPoint,norm_mul,hu,one_mul,norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),Real.exp_neg]
  have hm : MapsTo G (ball 0 1) (closedBall (G 0) 5) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm_sub,h.normalized]
    exact (norm_sub_le ..).trans (by rw [norm_one]; linarith [h.bound w hw])
  have hd := dist_le_div_mul_dist_of_mapsTo_ball h.analytic.differentiableOn hm hz
  rw [dist_zero_right,dist_comm,dist_eq_norm_sub,h.normalized,div_one,he] at hd
  have hh := norm_sub_norm_le (1:ℂ) (G z)
  rw [norm_one] at hh
  change _ ≤ ‖G z/z‖ ∧ ‖G z/z‖ ≤ _
  rw [norm_div,he,div_inv_eq_mul]
  have hp := Real.exp_pos s
  constructor
  · have hb := mul_le_mul_of_nonneg_right (hh.trans hd) hp.le
    rw [mul_assoc,inv_mul_cancel₀ hp.ne'] at hb
    linarith
  exact mul_le_mul_of_nonneg_right (h.bound _ hz) hp.le

def scale (X : ℝ) := 16*Real.exp (-(X*Real.log 2))
def radius := 4*Real.exp 16
def ray (G : ℂ → ℂ) (X : ℝ) := dynRay G 1 (scale X)

theorem scale_pos (X : ℝ) : 0 < scale X := by unfold scale; positivity

theorem scale_le (hx : 0 ≤ X) : scale X ≤ 16 := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx hl.le))
  unfold scale; linarith

theorem scale_ge (hx : X ≤ 1) : 8 ≤ scale X := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have he := Real.exp_le_exp.mpr (show -Real.log 2 ≤ -(X*Real.log 2) by nlinarith)
  rw [Real.exp_neg,Real.exp_log (by norm_num)] at he
  unfold scale; linarith

theorem shift (X : ℝ) : scale (X+1) = scale X/2 := by
  rw [scale,scale,add_mul,one_mul,neg_add,Real.exp_add,Real.exp_neg (Real.log _),
    Real.exp_log (by norm_num)]
  ring

theorem continuous_ray {c : ℂ} (h : ExternalSeries c G) : Continuous (ray G) := by
  have hf : Continuous scale := by unfold scale; fun_prop
  exact (ray_data h norm_one).1.comp_continuous hf (fun X => scale_pos X)

end LeanLibrary.ZeroRayTurns
