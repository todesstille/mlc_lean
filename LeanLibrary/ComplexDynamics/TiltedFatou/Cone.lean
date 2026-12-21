module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import LeanLibrary.ComplexDynamics.TiltedFatou.Planes

/-! A direct cone estimate for the square of the normalized derivative. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TiltedFatou

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

theorem radius_log : -Real.log (1-0.43^2) ≤ 0.23 := by
  rw [← Real.log_inv]
  exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

theorem normalized_square {v d L : ℂ} (hd : ‖1 - d‖ ≤ 0.16)
    (hL : ‖L‖ ≤ 0.23) (he : exp L * d = v^2) :
    ∃ a : ℝ, 0 < a ∧ ‖(a:ℂ) * v^2 - 1‖ ≤ 0.39 := by
  have hn : ‖exp (I * L.im) - 1‖ ≤ 0.23 := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs]
    exact (abs_im_le_norm _).trans hL
  have hm : ‖exp (I * L.im)‖ = 1 := by rw [mul_comm,norm_exp_ofReal_mul_I]
  refine ⟨Real.exp (-L.re),Real.exp_pos _,?_⟩
  rw [← he,ofReal_exp,← mul_assoc,← exp_add,
    show (↑(-L.re) : ℂ) + L = I * L.im by apply Complex.ext <;> simp]
  have hb := norm_add_le (exp (I * L.im) * (d-1)) (exp (I * L.im) - 1)
  rw [norm_mul,hm,one_mul,norm_sub_rev d] at hb
  rw [show exp (I * L.im) * d - 1 =
    exp (I * L.im) * (d-1) + (exp (I * L.im)-1) by ring]
  linarith

theorem norm_ellipse {v : ℂ} (hv : ‖v-1‖ ≤ 0.39) :
    0 < v.re ∧ |v.im| ≤ 0.43 * v.re := by
  have h := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hv
  rw [← normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,one_re,one_im] at h
  have hr : 0 < v.re := by nlinarith [sq_nonneg v.im]
  refine ⟨hr,(sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_⟩
  rw [sq_abs]
  nlinarith [sq_nonneg (v.re-0.844)]

theorem squared_cone {v : ℂ} {a : ℝ} (ha : 0 < a) (hv : ‖(a:ℂ)*v^2-1‖ ≤ 0.39) :
    0 < v.re^2 - v.im^2 ∧ |2 * v.re * v.im| ≤ 0.43 * (v.re^2 - v.im^2) := by
  obtain ⟨hp,hq⟩ := norm_ellipse hv
  rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hp hq
  rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos ha,mul_left_comm] at hq
  have hh : (v^2).re = v.re^2 - v.im^2 := by rw [sq,mul_re,sq,sq]
  have hi : (v^2).im = 2 * v.re * v.im := by rw [sq,mul_im];ring
  rw [hh] at hp hq
  rw [hi] at hq
  exact ⟨pos_of_mul_pos_right hp ha.le,le_of_mul_le_mul_left hq ha⟩

theorem cone_abs {v : ℂ} {a : ℝ} (ha : 0 < a) (hv : ‖(a:ℂ)*v^2-1‖ ≤ 0.39) :
    v.re ≠ 0 ∧ |v.im| ≤ 0.21 * |v.re| := by
  obtain ⟨hp,hq⟩ := squared_cone ha hv
  have hn : v.re ≠ 0 := by intro h;rw [h] at hp;nlinarith [sq_nonneg v.im]
  rw [abs_mul,abs_mul, abs_of_pos zero_lt_two,← sq_abs v.re,← sq_abs v.im] at hq
  refine ⟨hn,?_⟩
  by_contra! h
  have hx := abs_pos.mpr hn
  nlinarith [mul_lt_mul_of_pos_left h hx, (sq_lt_sq₀ (by positivity) (abs_nonneg _)).mpr h]

theorem derivative_cone (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ)
    (he : Direction e) (hz : 23.38 ≤ (z * conj e).re) :
    let v := deriv (coord f Φ) z * (F f z - z)
    v.re ≠ 0 ∧ |v.im| ≤ 0.21 * |v.re| := by
  obtain ⟨E,hE,hL⟩ := deep_estimate hf hc he hz
  have hb : ‖2 * E‖ ≤ 0.23 := by
    rw [norm_mul, norm_ofNat]
    linarith [radius_log]
  obtain ⟨a,ha,hv⟩ := normalized_square (common_deriv hf he hz) hb hE
  exact cone_abs ha hv

end LeanLibrary.TiltedFatou
