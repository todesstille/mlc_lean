module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import LeanLibrary.ComplexDynamics.Golusin.Trace

/-! The logarithmic kernel and its exact reproducing identity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Golusin

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {γ η : ℝ → ℂ} {f g : ℂ → ℂ} {z w c : ℂ} {r R : ℝ}

/-- The holomorphic part of the logarithm of the reflected pole. -/
def kernel (r : ℝ) (w z : ℂ) := log (1 - conj w * z / (r : ℂ)^2)

def cost (w : ℂ) (r : ℝ) := -Real.log (1 - ‖w‖ ^ 2 / r ^ 2)

theorem kernel_slit (hw : ‖w‖ < r) (hz : z ∈ closedBall (0 : ℂ) r) :
    1 - conj w * z / (r : ℂ)^2 ∈ slitPlane := by
  have hr := (norm_nonneg w).trans_lt hw
  rw [mem_closedBall, dist_zero_right] at hz
  rw [sub_eq_add_neg]
  apply mem_slitPlane_of_norm_lt_one
  rw [norm_neg, norm_div, norm_mul, norm_conj, norm_pow, norm_real, Real.norm_of_nonneg hr.le,
    div_lt_one (by positivity), sq]
  exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt (by gcongr)

theorem kernel_analytic (hw : ‖w‖ < r) : AnalyticOnNhd ℂ (kernel r w) (closedBall 0 r) :=
  fun _ hz => (analyticAt_const.fun_sub ((analyticAt_const.fun_mul analyticAt_id).fun_div
    analyticAt_const (pow_ne_zero 2 (ofReal_ne_zero.mpr ((norm_nonneg w).trans_lt hw).ne')))).clog
      (kernel_slit hw hz)

theorem kernel_cost (hw : ‖w‖ < r) :
    kernel r w 0 - kernel r w w = (cost w r : ℂ) := by
  have hr := (norm_nonneg w).trans_lt hw
  have h : 0 < 1 - ‖w‖ ^ 2 / r ^ 2 := sub_pos.mpr
    ((div_lt_one (by positivity)).mpr (by gcongr))
  simp [kernel, cost, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, ofReal_log h.le]

theorem reflect_exp (hw : ‖w‖ < r) (t : ℝ) :
    exp (conj (traceOn r (kernel r w) t)) = 1 - w / circleMap 0 r t := by
  have hr := (norm_nonneg w).trans_lt hw
  have hm := circleMap_mem_closedBall (0 : ℂ) hr.le t
  have he : circleMap 0 r t * conj (circleMap 0 r t) = (r : ℂ)^2 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_circleMap_zero, abs_of_pos hr, ofReal_pow]
  have hne : circleMap 0 r t ≠ 0 := circleMap_ne_center hr.ne'
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [exp_conj, traceOn, kernel, exp_log (slitPlane_ne_zero (kernel_slit hw hm))]
  simp only [map_sub, map_one, map_div₀, map_mul, starRingEnd_self_apply, map_pow, conj_ofReal]
  congr 1
  field_simp
  linear_combination w * he

theorem circle_avoids (hw : ‖w‖ < r) (t : ℝ) : circleMap 0 r t - w ≠ 0 := by
  apply sub_ne_zero.mpr
  apply ne_of_apply_ne norm
  rw [norm_circleMap_zero, abs_of_pos ((norm_nonneg w).trans_lt hw)]
  exact hw.ne'

theorem reflect_deriv (hw : ‖w‖ < r) (t : ℝ) :
    conj (deriv (traceOn r (kernel r w)) t) =
      circleMap 0 r t * I * ((circleMap 0 r t - w)⁻¹ - (circleMap 0 r t - 0)⁻¹) := by
  have hr := (norm_nonneg w).trans_lt hw
  have hz : circleMap 0 r t ≠ 0 := circleMap_ne_center hr.ne'
  have hn := circle_avoids hw t
  have h := ((trace_loop hr.le (kernel_analytic hw)).conj_deriv t).cexp
  rw [show (fun s => exp (conj (traceOn r (kernel r w) s))) =
    (fun s => 1 - w / circleMap 0 r s) from funext (reflect_exp hw)] at h
  apply mul_left_cancel₀ (exp_ne_zero (conj (traceOn r (kernel r w) t)))
  rw [h.unique ((hasDerivAt_const _ (1 : ℂ)).sub
    ((hasDerivAt_const _ w).div (hasDerivAt_circleMap 0 r t) hz)), reflect_exp hw, sub_zero]
  field_simp
  ring

def pole (r : ℝ) (w : ℂ) (f : ℂ → ℂ) (t : ℝ) :=
  circleMap 0 r t * I * ((circleMap 0 r t - w)⁻¹ * traceOn r f t)

theorem pole_integrable (hw : ‖w‖ < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    IntervalIntegrable (pole r w f) volume 0 (2 * Real.pi) := by
  have h := trace_loop ((norm_nonneg w).trans_lt hw).le hf
  exact (((continuous_circleMap 0 r).mul continuous_const).mul
    ((((continuous_circleMap 0 r).sub continuous_const).inv₀ (circle_avoids hw)).mul
      h.diff.continuous)).intervalIntegrable _ _

theorem pole_integral (hw : ‖w‖ < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    (∫ t in (0:ℝ)..2 * Real.pi, pole r w f t) = 2 * Real.pi * I * f w := by
  have h := hf.differentiableOn.circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr hw)
  simpa only [circleIntegral, deriv_circleMap, smul_eq_mul, pole, traceOn] using h

theorem reproduce (hw : ‖w‖ < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    pair (traceOn r (kernel r w)) (traceOn r f) = 2 * Real.pi * I * (f 0 - f w) := by
  have hr := (norm_nonneg w).trans_lt hw
  have ho : ‖(0:ℂ)‖ < r := by simpa
  rw [(trace_loop hr.le (kernel_analytic hw)).parts (trace_loop hr.le hf), mul_sub,
    ← pole_integral ho hf, ← pole_integral hw hf, ← neg_sub, ← intervalIntegral.integral_sub
      (pole_integrable hw hf) (pole_integrable ho hf)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [pole]
  rw [reflect_deriv hw t]
  ring

theorem kernel_area (hw : ‖w‖ < r) :
    area (traceOn r (kernel r w)) = 2 * Real.pi * cost w r := by
  rw [area, reproduce hw (kernel_analytic hw), kernel_cost hw]
  simp [mul_im, mul_re]

/-- Comparison with the kernel bounds the oscillation at its two poles. -/
theorem oscillation (hw : ‖w‖ < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (ha : area (traceOn r f) ≤ 2 * Real.pi * cost w r) : ‖f 0 - f w‖ ≤ cost w r := by
  have hr := (norm_nonneg w).trans_lt hw
  apply le_of_mul_le_mul_left _ Real.two_pi_pos
  by_cases hz : f 0 - f w = 0
  · rw [hz, norm_zero, mul_zero]
    exact (trace_nonneg hr.le hf).trans ha
  let c := (f 0 - f w) / (‖f 0 - f w‖ : ℂ)
  have hc : ‖c‖ = 1 := by
    simp [c, div_self (norm_ne_zero_iff.mpr hz)]
  have he : conj c * (f 0 - f w) = (‖f 0 - f w‖ : ℂ) := by
    unfold c
    rw [map_div₀, conj_ofReal, div_mul_eq_mul_div, ← normSq_eq_conj_mul_self,
      normSq_eq_norm_sq, ofReal_pow, sq, mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr hz))]
  rw [← kernel_area hw] at ha
  have h := trace_bound hr.le hf (kernel_analytic hw) ha hc
  rw [reproduce hw hf, mul_left_comm, he, kernel_area hw] at h
  simpa [mul_im, mul_re] using h

end LeanLibrary.Golusin
