module

public import LeanLibrary.ComplexDynamics.QuadrantMotion.Depth

/-! QuadrantMotion — Factors. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadrantMotion

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

def first (a z : ℂ) := (z+a)/(z+conj a)
def second (a w : ℂ) := (w-conj a-2*I*(param a).im)/(w-conj a)
def factor (a z : ℂ) := first a z * second a (step a z)

theorem sep (h : Shape a σ) (hz : z.im < 0) : σ ≤ ‖z-conj a‖ := by
  refine le_trans ?_ (abs_im_le_norm _)
  rw [sub_im,conj_im,h.im]
  exact le_trans (by linarith : σ ≤ -(z.im- - -σ)) (neg_le_abs _)

theorem right (h : Shape a σ) (hz : 0 ≤ z.re) : 1/2 ≤ ‖z+conj a‖ := by
  refine le_trans ?_ (re_le_norm _)
  rw [add_re,conj_re]; linarith [h.left]

theorem relation (h : Shape a σ) (hz : Point R z) (hw : Point R (step a z)) :
    disk a (step a z) = disk a z * factor a z := by
  have hn := norm_pos_iff.mp (h.pos.trans_le (sep h hz.im))
  have hm := norm_pos_iff.mp (h.pos.trans_le (sep h hw.im))
  have hp := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (right h hz.re))
  have hi : 2*I*(param a).im = param a - conj (param a) := by
    apply Complex.ext <;> simp; ring
  have he : step a z - conj a - 2*I*(param a).im = (z-conj a)*(z+conj a) := by
    rw [hi]
    simp only [step,quadraticMap,param,map_mul,map_sub,map_one]; ring
  have he' : step a z-a = (z-a)*(z+a) := by unfold step quadraticMap param; ring
  unfold disk factor first second
  rw [he,he']
  field_simp

theorem square (h : Shape a σ) :
    ‖z-conj a‖^2 - ‖z-a‖^2 = 4*σ*(-z.im) := by
  simp only [← normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,conj_re,conj_im,h.im]; ring

theorem unit (h : Shape a σ) (hz : z.im < 0) : ‖disk a z‖ < 1 := by
  rw [disk,norm_div,div_lt_one (h.pos.trans_le (sep h hz))]
  nlinarith [square (z := z) h,h.pos,norm_nonneg (z-conj a),norm_nonneg (z-a)]

theorem square_first (h : Shape a σ) (hz : Point R z) :
    (‖first a z‖^2-1)*‖z+conj a‖^2 = 4*σ*(-z.im) := by
  have hp : 0 < ‖z+conj a‖ := lt_of_lt_of_le (by norm_num) (right h hz.re)
  rw [first,norm_div,div_pow,sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
  simp only [← normSq_eq_norm_sq,normSq_apply,add_re,add_im,conj_re,conj_im,h.im]
  ring

theorem square_second (h : Shape a σ) (hw : w.im < 0) :
    (‖second a w‖^2-1)*‖w-conj a‖^2 =
      4*(param a).im*(σ-w.im+(param a).im) := by
  have hp := h.pos.trans_le (sep h hw)
  rw [second,norm_div,div_pow,sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
  simp only [← normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,conj_re,conj_im,h.im,
    mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,re_ofNat,im_ofNat]
  ring

end LeanLibrary.QuadrantMotion
