module

public import LeanLibrary.ComplexDynamics.QuadrantMotion.Factors

/-! QuadrantMotion — Radial. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadrantMotion

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

theorem first_bounds (h : Shape a σ) (hz : Point R z) :
    1 ≤ ‖first a z‖ ∧ ‖first a z‖ - 1 ≤ 16*σ*(-z.im) := by
  have he := square_first h hz
  have hh : 0 < 4*σ*(-z.im) := mul_pos (mul_pos (by norm_num) h.pos) (neg_pos.mpr hz.im)
  rw [← he] at hh
  have hu := pos_of_mul_pos_left hh (sq_nonneg _)
  have hl := right h hz.re
  have hv : 1 ≤ ‖first a z‖ := by nlinarith [norm_nonneg (first a z)]
  refine ⟨hv,?_⟩
  have hi := mul_le_mul_of_nonneg_left (show 1/4 ≤ ‖z+conj a‖^2 by nlinarith) hu.le
  nlinarith [sq_nonneg (‖first a z‖-1)]

theorem second_lower (h : Shape a σ) (hw : w.im < 0) : 1 ≤ ‖second a w‖ := by
  have he := square_second h hw
  have hh : 0 < 4*(param a).im*(σ-w.im+(param a).im) :=
    mul_pos (mul_pos (by norm_num) h.up) (by linarith [h.pos,h.up])
  rw [← he] at hh
  have hu := pos_of_mul_pos_left hh (sq_nonneg _)
  nlinarith [norm_nonneg (second a w)]

theorem second_close (h : Shape a σ) (hw : w.im < 0) {C : ℝ}
    (hc : (param a).im ≤ C*σ^3) :
    ‖second a w - 1‖ ≤ 2*C*σ^2 := by
  have hp := h.pos.trans_le (sep h hw)
  have hn := norm_pos_iff.mp hp
  have he : 0 < C := pos_of_mul_pos_left (h.up.trans_le hc) (pow_nonneg h.pos.le _)
  rw [second,sub_div,div_self hn,sub_right_comm,sub_self,zero_sub,norm_neg,
    norm_div,norm_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos h.up,
    Complex.norm_ofNat]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ 2*C*σ^2*σ := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (sep h hw) (by positivity)

theorem radial {u f g v : ℝ} (hu : 0 ≤ u) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (hv : v = u*(f*g)) (hb : v ≤ 1) :
    0 ≤ v-u ∧ v-u ≤ (f-1)+(g-1) := by
  have hx : u ≤ u*f := by nlinarith
  have hy : u*f ≤ v := by nlinarith [mul_nonneg (hu.trans hx) (sub_nonneg.mpr hg)]
  refine ⟨by linarith,?_⟩
  have hc := mul_le_mul_of_nonneg_right (hy.trans hb) (sub_nonneg.mpr hg)
  have hd := mul_le_mul_of_nonneg_right (hx.trans (hy.trans hb)) (sub_nonneg.mpr hf)
  linarith

theorem drift (h : Shape a σ) (hz : Point R z) (hw : Point R (step a z)) {C : ℝ}
    (hc : (param a).im ≤ C*σ^3) :
    0 ≤ depth a z - depth a (step a z) ∧
    depth a z - depth a (step a z) ≤ 16*σ*(-z.im)+2*C*σ^2 := by
  have he := congrArg (fun x : ℂ => ‖x‖) (relation h hz hw)
  simp only [factor,norm_mul] at he
  obtain ⟨ha,hb⟩ := first_bounds h hz
  obtain ⟨hd,hk⟩ := radial (norm_nonneg _) ha (second_lower h hw.im) he (unit h hw.im).le
  have hi := norm_sub_norm_le (second a (step a z)) 1
  rw [norm_one] at hi
  unfold depth
  exact ⟨by linarith,by linarith [second_close h hw.im hc]⟩

end LeanLibrary.QuadrantMotion
