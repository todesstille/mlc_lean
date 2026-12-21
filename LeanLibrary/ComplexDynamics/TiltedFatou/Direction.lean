module

public import LeanLibrary.ComplexDynamics.TiltedFatou.Cone

/-! From the displacement disk to linear bounds on the direction of the derivative. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TiltedFatou

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

variable {v q : ℂ} {a : ℝ}

theorem projected_error (w : ℂ) : |w.im| + 0.21 * |w.re| ≤ 1.022 * ‖w‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,← normSq_eq_norm_sq,normSq_apply]
  nlinarith [sq_nonneg (|w.re| - 0.21 * |w.im|),sq_abs w.im,sq_abs w.re,
    sq_nonneg w.re,sq_nonneg w.im]

theorem center_cone (ha : 0 < a) (hc : ‖v - a * q‖ ≤ a * 3.732)
    (hu : |(u*v).im| ≤ 0.21 * |(u*v).re|) :
    |(u*q).im| ≤ 0.21 * |(u*q).re| + 3.82 * ‖u‖ := by
  let w := u * v - ↑a * (u*q)
  have hn : ‖w‖ ≤ ‖u‖ * (a * 3.732) := by
    rw [show w = u * (v - a * q) by unfold w; ring, norm_mul]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  have hi : a * |(u*q).im| ≤ |(u*v).im| + |w.im| := by
    have hh := abs_sub (u*v).im w.im
    have he : (u*v).im - w.im = a * (u*q).im := by
      unfold w
      rw [sub_im,sub_sub_cancel,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    rw [he,abs_mul,abs_of_pos ha] at hh
    linarith
  have hr : |(u*v).re| ≤ |w.re| + a * |(u*q).re| := by
    have hh := abs_add_le w.re (a * (u*q).re)
    rw [abs_mul,abs_of_pos ha,show w.re + a * (u*q).re = (u*v).re by
      unfold w;rw [sub_re,mul_re (a:ℂ),ofReal_re,ofReal_im];ring] at hh
    exact hh
  apply le_of_mul_le_mul_left _ ha
  linarith [projected_error w, mul_nonneg ha.le (norm_nonneg u)]

theorem center_bounds (he : Direction e) :
    10.99 ≤ (center e 1.36).re ∧ (center e 1.36).re ≤ 11 ∧
    |(center e 1.36).im| ≤ 0.681 := by
  have hh : e.re * e.re + e.im * e.im = 1 := by
    rw [← normSq_apply,normSq_eq_norm_sq,he.unit,one_pow]
  have hi : |e.im| ≤ 0.5007 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    nlinarith [he.lo]
  norm_num [ExteriorStep.center]
  obtain ⟨hl,hu⟩ := abs_le.mp hi
  refine ⟨by linarith [he.lo],by linarith [he.hi],?_⟩
  linarith

theorem scalar_cone (hc : 10.99 ≤ q.re) (hc' : q.re ≤ 11) (hd : |q.im| ≤ 0.681)
    (hu : |(u*q).im| ≤ 0.21 * |(u*q).re| + 3.82 * ‖u‖) :
    |u.im| ≤ 0.72 * |u.re| := by
  have hx : |(u*q).re| ≤ |u.re| * 11 + |u.im| * 0.681 := by
    rw [mul_re]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by linarith : 0 < q.re)]
    gcongr
  have hy : |u.im| * 10.99 ≤ |(u*q).im| + |u.re| * 0.681 := by
    have hh := abs_sub (u*q).im (u.re*q.im)
    rw [mul_im,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos (by linarith : 0 < q.re)] at hh
    rw [mul_im]
    exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans (hh.trans (by gcongr))
  have hi : 10.84 * |u.im| - 3 * |u.re| ≤ 3.82 * ‖u‖ := by
    linarith [abs_nonneg u.im,abs_nonneg u.re]
  by_contra! h
  have hn := (sq_le_sq₀ (by linarith [abs_nonneg u.re]) (by positivity)).mpr hi
  rw [mul_pow,← normSq_eq_norm_sq,normSq_apply,← sq u.re,← sq u.im,← sq_abs u.re,← sq_abs u.im] at hn
  nlinarith [sq_pos_of_pos (sub_pos.mpr h),mul_nonneg (abs_nonneg u.re) (sub_pos.mpr h).le,
    sq_nonneg |u.re|]

theorem projected_cone (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ)
    (he : Direction e) (hz : 23.38 ≤ (z * conj e).re) :
    let v := deriv (coord f Φ) z * ExteriorStep.center e 1.36
    |v.im| ≤ 0.21 * |v.re| + 3.82 * ‖deriv (coord f Φ) z‖ := by
  obtain ⟨a,ha,_,hd⟩ := common_far hf he hz
  exact center_cone (by linarith : 0 < a) hd (derivative_cone hf hc he hz).2

theorem derivative_unsigned (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ)
    (he : Direction e) (hz : 23.38 ≤ (z * conj e).re) :
    (deriv (coord f Φ) z).re ≠ 0 ∧
    |(deriv (coord f Φ) z).im| ≤ 0.72 * |(deriv (coord f Φ) z).re| := by
  obtain ⟨ha,hb,hd⟩ := center_bounds he
  have hh := scalar_cone ha hb hd (projected_cone hf hc he hz)
  refine ⟨fun hn => ?_,hh⟩
  rw [hn,abs_zero,mul_zero,abs_nonpos_iff] at hh
  have h := (derivative_cone hf hc he hz).1
  exact h (by rw [show deriv (coord f Φ) z = 0 from Complex.ext hn hh,zero_mul,zero_re])

end LeanLibrary.TiltedFatou
