module

public import LeanLibrary.ComplexDynamics.OddRotation.Area

/-! Odd part of the logarithmic reproducing kernel and its exact energy. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OddRotation

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.Golusin
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b R : ℝ}

variable {γ η ξ : ℝ → ℂ}

theorem difference_pair (h : Loop γ) (k : Loop η) (l : Loop ξ) :
    pair (fun t => γ t - η t) ξ = pair γ ξ - pair η ξ := by
  unfold pair
  rw [← intervalIntegral.integral_sub (h.integrable l) (k.integrable l)]
  apply intervalIntegral.integral_congr
  intro t _
  simp [sub_mul]

def halfKernel (r : ℝ) (w z : ℂ) := (1/2)*(kernel r (-w) z-kernel r w z)

def energy (w : ℂ) (r : ℝ) :=
  (Real.log (1+‖w‖^2/r^2) - Real.log (1-‖w‖^2/r^2))/2

theorem half_analytic (hw : ‖w‖ < r) : AnalyticOnNhd ℂ (halfKernel r w) (closedBall 0 r) :=
  fun _ hz => analyticAt_const.mul
    ((kernel_analytic (w := -w) (by rwa [norm_neg]) _ hz).sub (kernel_analytic hw _ hz))

theorem half_odd (r : ℝ) (w z : ℂ) : halfKernel r w (-z) = -halfKernel r w z := by
  simp only [halfKernel,kernel,map_neg,neg_mul,mul_neg,neg_neg]
  ring

theorem half_diagonal (hw : ‖w‖ < r) : halfKernel r w w = ↑(energy w r) := by
  have hr := (norm_nonneg w).trans_lt hw
  have h : 0 < 1 - ‖w‖^2/r^2 := sub_pos.mpr
    ((div_lt_one (by positivity)).mpr (by gcongr))
  have k : 0 < 1 + ‖w‖^2/r^2 := by positivity
  simp only [halfKernel,kernel,map_neg,neg_mul,neg_div,sub_neg_eq_add,← normSq_eq_conj_mul_self,
    normSq_eq_norm_sq,energy,ofReal_div,ofReal_sub,ofReal_ofNat,ofReal_log h.le,ofReal_log k.le,
    ofReal_add,ofReal_one,ofReal_pow]
  ring

theorem half_pair (hw : ‖w‖ < r) (ha : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hf : f (-w) = -f w) :
    pair (traceOn r (halfKernel r w)) (traceOn r f) = 2*Real.pi*I*f w := by
  have hr := (norm_nonneg w).trans_lt hw
  have hm : ‖-w‖ < r := by rwa [norm_neg]
  change pair (fun t => (1/2)*(traceOn r (kernel r (-w)) t - traceOn r (kernel r w) t))
    (traceOn r f) = _
  rw [scale_pair,difference_pair (trace_loop hr.le (kernel_analytic hm))
    (trace_loop hr.le (kernel_analytic hw)) (trace_loop hr.le ha),
    reproduce hm ha,reproduce hw ha,hf,map_div₀,map_one,map_ofNat]
  ring

theorem half_area (hw : ‖w‖ < r) : area (traceOn r (halfKernel r w)) =
    2*Real.pi*energy w r := by
  rw [area,half_pair hw (half_analytic hw) (half_odd r w w),half_diagonal hw]
  simp [mul_im,mul_re]

/-- A direct Dirichlet estimate, with the energy of the odd kernel.
The terms on the right can also be balanced by scaling the function. -/
theorem odd_estimate (hw : ‖w‖ < r) (ha : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hf : f (-w) = -f w) (hb : area (traceOn r f) ≤ 2*Real.pi * R) :
    2 * ‖f w‖ ≤ R + energy w r := by
  have hr := (norm_nonneg w).trans_lt hw
  have hk := half_analytic hw
  by_cases hn : f w = 0
  · have hh := trace_nonneg hr.le hk
    rw [half_area hw] at hh
    rw [hn,norm_zero]
    apply le_of_mul_le_mul_left _ Real.two_pi_pos
    linarith [trace_nonneg hr.le ha]
  let c := f w / (‖f w‖:ℂ)
  have hc : ‖c‖ = 1 := by simp [c,div_self (norm_ne_zero_iff.mpr hn)]
  have he : conj c * f w = ↑‖f w‖ := by
    unfold c
    rw [map_div₀,conj_ofReal,div_mul_eq_mul_div,← normSq_eq_conj_mul_self,normSq_eq_norm_sq,
      ofReal_pow,sq,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))]
  have hh := trace_nonneg hr.le (ha.sub ((analyticOnNhd_const (v := c)).mul hk))
  change 0 ≤ area (fun t => traceOn r f t - c * traceOn r (halfKernel r w) t) at hh
  rw [(trace_loop hr.le ha).area_sub_unit (trace_loop hr.le hk) hc,half_area hw,
    half_pair hw ha hf,mul_left_comm,he] at hh
  simp [mul_im,mul_re] at hh
  apply le_of_mul_le_mul_left _ Real.two_pi_pos
  linarith

theorem odd_tail (hf : IsSchlicht f) (hw : ‖w‖ < r) (hr : r < 1)
    (hn : w ≠ 0) (ho : f (-w) = -f w) :
    2 * ‖tail f w‖ ≤ 1/r^2 + energy w r := by
  apply odd_estimate hw ((tail_analytic hf).mono (closedBall_subset_ball hr))
  · rw [tail_eq hf (neg_ne_zero.mpr hn),ho,tail_eq hf hn,inv_neg,inv_neg]
    ring
  · rw [← mul_div_assoc,mul_one]
    exact tail_area hf ((norm_nonneg _).trans_lt hw) hr

end LeanLibrary.OddRotation
