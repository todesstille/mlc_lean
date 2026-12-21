module

public import LeanLibrary.ComplexDynamics.BoundedDropLimit.Result

/-! Part I §4. Motion by a quadratic map in the fourth quadrant. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadrantMotion

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

/-- Parameter with the indicated fixed point. -/
def param (a : ℂ) := a*(1-a)
def step (a : ℂ) := quadraticMap (param a)
def disk (a z : ℂ) := (z-a)/(z-conj a)
def depth (a z : ℂ) : ℝ := 1-‖disk a z‖

structure Shape (a : ℂ) (σ : ℝ) : Prop where
  pos : 0 < σ
  small : σ ≤ 1/8
  im : a.im = -σ
  left : 1/2 < a.re
  right : a.re ≤ 3/4

structure Point (R : ℝ) (z : ℂ) : Prop where
  re : 0 ≤ z.re
  im : z.im < 0
  bound : ‖z‖ ≤ R

theorem Shape.vertical (h : Shape a σ) : (param a).im = (2*a.re-1)*σ := by
  simp [param,mul_im,h.im]; ring

theorem Shape.up (h : Shape a σ) : 0 < (param a).im := by
  rw [h.vertical]; exact mul_pos (by linarith [h.left]) h.pos

theorem Shape.norms (h : Shape a σ) : ‖a‖ ≤ 1 ∧ ‖1-a‖ ≤ 1 := by
  have h₁ := h.left
  have h₂ := h.right
  constructor
  · apply (norm_le_abs_re_add_abs_im _).trans
    rw [h.im,abs_neg,abs_of_pos h.pos,abs_of_pos (show 0 < a.re by linarith)]
    linarith [h.small]
  apply (norm_le_abs_re_add_abs_im _).trans
  simp only [sub_re,sub_im,one_re,one_im,h.im,zero_sub,neg_neg]
  rw [abs_of_pos h.pos,abs_of_pos (show 0 < 1-a.re by linarith)]
  linarith [h.small]

theorem lower_quotient (hz : z.im < 0) (hw : w.im < 0) :
    arg (w/z) = arg w - arg z := by
  have hn : z ≠ 0 := fun e => by simp [e] at hz
  have hm : w ≠ 0 := fun e => by simp [e] at hw
  have h₀ := arg_neg_iff.mpr hz
  have h₁ := arg_neg_iff.mpr hw
  have hi : arg z⁻¹ = -arg z := by rw [arg_inv,ite_eq_right (by linarith [Real.pi_pos])]
  rw [div_eq_mul_inv,arg_mul hm (inv_ne_zero hn),hi,sub_eq_add_neg]
  rw [hi]
  exact ⟨by linarith [neg_pi_lt_arg w],by linarith [neg_pi_lt_arg z]⟩

theorem small_arg (hz : 0 ≤ z.re) : |arg z| ≤ 2*(|z.im| / ‖z‖) := by
  have h := Real.mul_abs_le_abs_sin (abs_arg_le_pi_div_two_iff.mpr hz)
  rw [sin_arg,abs_div,abs_of_nonneg (norm_nonneg _)] at h
  have h₂ : (1:ℝ)/2 ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_lt_four])
  linarith [mul_le_mul_of_nonneg_right h₂ (abs_nonneg (arg z))]

theorem neg_bound (hz : z.im < 0) : arg z ≤ z.im / ‖z‖ := by
  have hh := Real.sin_le (neg_nonneg.mpr (arg_neg_iff.mpr hz).le)
  rw [Real.sin_neg,sin_arg] at hh
  linarith

theorem identity (h : Shape a σ) (hz : Point R z) (hw : Point R (step a z)) :
    arg (step a z - (1-a)) - arg (z-(1-a)) = arg (z+(1-a)) := by
  have hl : ∀ x : ℂ, Point R x → (x-(1-a)).im < 0 := by
    intro x hx
    simp only [sub_im,one_im,h.im]; linarith [hx.im,h.pos]
  rw [← lower_quotient (hl z hz) (hl _ hw)]
  congr 1
  apply (div_eq_iff (show z-(1-a) ≠ 0 from fun e => by have := hl z hz; simp [e] at this)).mpr
  unfold step quadraticMap param
  ring

end LeanLibrary.QuadrantMotion
