module

public import LeanLibrary.ComplexDynamics.QuadrantMotion.Radial

/-! QuadrantMotion — Angle. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadrantMotion

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

theorem first_close (h : Shape a σ) (hz : 0 ≤ z.re) : ‖first a z-1‖ ≤ 4*σ := by
  have hh := right h hz
  have hp : 0 < ‖z+conj a‖ := by linarith
  have hn := norm_pos_iff.mp hp
  have hi : z+a-(z+conj a) = -2*I*σ := by
    apply Complex.ext <;> simp [h.im]; ring
  rw [first,div_sub_one hn,hi,norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,
    norm_I,norm_real,Real.norm_eq_abs,abs_of_pos h.pos]
  exact (div_le_iff₀ hp).mpr (by nlinarith [h.pos])

theorem near_angle (hz : ‖z-1‖ ≤ 1/2) :
    |arg z| ≤ 4*‖z-1‖ := by
  have hv := abs_re_le_norm (z-1)
  rw [sub_re,one_re] at hv
  have hr : 1/2 ≤ z.re := by linarith [(abs_le.mp hv).1]
  have hn := hr.trans (re_le_norm z)
  have he := abs_im_le_norm (z-1)
  rw [sub_im,one_im,sub_zero] at he
  refine (small_arg (by linarith)).trans ?_
  have hi : |z.im| / ‖z‖ ≤ 2*‖z-1‖ := by
    apply (div_le_iff₀ (by linarith : 0 < ‖z‖)).mpr
    nlinarith [norm_nonneg (z-1)]
  linarith

theorem first_angle (h : Shape a σ) (hz : Point R z) :
    -16*σ ≤ arg (first a z) ∧ arg (first a z) ≤ -σ/(2*(R+1)^2) := by
  have hh := first_close h hz.re
  have hi := near_angle (hh.trans (by linarith [h.small]))
  refine ⟨by linarith [(abs_le.mp hi).1],?_⟩
  have hb : ‖z+conj a‖ ≤ R+1 := by
    apply (norm_add_le ..).trans; rw [norm_conj]; exact add_le_add hz.bound h.norms.1
  have hr := right h hz.re
  have hn : 0 < ‖z+conj a‖ := by linarith
  have hp : 0 < R+1 := hn.trans_le hb
  have he : (first a z).im = (-2*σ*(z.re+a.re))/‖z+conj a‖^2 := by
    simp only [first,div_im,normSq_eq_norm_sq,add_im,add_re,conj_re,conj_im,h.im]
    ring
  have hg : (first a z).im ≤ -σ/(R+1)^2 := by
    rw [he]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H₁ : -2*σ*(z.re+a.re) ≤ -σ := by nlinarith [h.pos,h.left,hz.re]
    have H₂ := pow_le_pow_left₀ hn.le hb 2
    exact (mul_le_mul_of_nonneg_right H₁ (sq_nonneg _)).trans
      (mul_le_mul_of_nonpos_left H₂ (neg_nonpos.mpr h.pos.le))
  have hs := h.pos
  have hx : (first a z).im < 0 := hg.trans_lt (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have hn' := lt_of_lt_of_le zero_lt_one (first_bounds h hz).1
  have hm := norm_sub_norm_le (first a z) 1
  rw [norm_one] at hm
  have hy : ‖first a z‖ ≤ 2 := by linarith [h.small]
  apply (neg_bound hx).trans
  calc
    _ ≤ (first a z).im / 2 := (div_le_div_iff₀ hn' (by norm_num)).mpr
      (mul_le_mul_of_nonpos_left hy hx.le)
    _ ≤ (-σ/(R+1)^2)/2 := by gcongr
    _ = _ := by field_simp

end LeanLibrary.QuadrantMotion
