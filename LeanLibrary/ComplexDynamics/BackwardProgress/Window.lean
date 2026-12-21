module

public import LeanLibrary.ComplexDynamics.QuadrantDisks.Result

/-! Part I §4. A telescoping bound on the time to penetrate the disk. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BackwardProgress

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

/-- Smallness at the scale of the angular velocity. -/
structure Window (a : ℂ) (σ R b C t : ℝ) : Prop where
  shape : Shape a σ
  radius : 0 ≤ R
  low : b*σ^3 ≤ (param a).im
  high : (param a).im ≤ C*σ^3
  pos : 0 < b
  speed : 0 < t
  fit : 16*t*(R+1)^2 ≤ 1
  fine : 32*C*σ*(R+1)^2 ≤ 1

structure Ratio (f : ℂ) (σ t : ℝ) : Prop where
  one : 1 ≤ ‖f‖
  two : ‖f‖ ≤ 2
  close : ‖f-1‖ ≤ 6*σ
  rise : t*σ ≤ (f⁻¹).im

theorem inverse (h : Shape a σ) (hf : 1 ≤ ‖f‖) (hc : ‖f-1‖ ≤ 6*σ)
    (hi : arg f ≤ -(4*t*σ)) (ht : 0 < t) : Ratio f σ t := by
  have hn := norm_sub_norm_le f 1
  rw [norm_one] at hn
  have hu : ‖f‖ ≤ 2 := by linarith [h.small]
  refine ⟨hf,hu,hc,?_⟩
  have hr : 0 ≤ f.re := by
    have := abs_le.mp ((abs_re_le_norm _).trans hc)
    rw [sub_re,one_re] at this
    linarith [this.1,h.small]
  have hs := h.pos
  have hl := Real.mul_le_sin (show 0 ≤ -arg f by nlinarith)
    (neg_le.mpr (by linarith [(abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hr)).1]))
  have hp : (1:ℝ)/2 ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  rw [Real.sin_neg,sin_arg,← neg_div] at hl
  have hv : 2*t*σ ≤ -f.im/‖f‖ := by
    linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ -arg f by nlinarith)]
  have he : 0 < ‖f‖ := by linarith
  rw [inv_im,normSq_eq_norm_sq,pow_two,← div_div]
  exact (le_div_iff₀ he).mpr (by nlinarith [mul_le_mul_of_nonneg_left hu (mul_pos ht hs).le])

theorem control (g : Window a σ R b C t) (hz : Point R z) (hw : Point R (step a z)) :
    Ratio (factor a z) σ t := by
  have hs := g.shape.pos
  have hR := g.radius
  have hp : 0 < C := pos_of_mul_pos_left (g.shape.up.trans_le g.high) (pow_nonneg hs.le _)
  have he : 2*C*σ^2 ≤ σ := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ (R+1)^2 by nlinarith) (show 0 ≤ 32*C*σ by positivity)
    nlinarith [g.fine,mul_le_mul_of_nonneg_right (show 2*C*σ ≤ 1 by linarith [g.fine, mul_pos hp hs]) hs.le]
  have ha := first_close g.shape hz.re
  have hg := second_close g.shape hw.im g.high
  have hh : ‖first a z‖ ≤ 2 := by
    have := norm_sub_norm_le (first a z) 1
    rw [norm_one] at this
    linarith [g.shape.small]
  apply inverse g.shape _ _ _ g.speed
  · rw [factor,norm_mul]
    exact one_le_mul_of_one_le_of_one_le (first_bounds g.shape hz).1 (second_lower g.shape hw.im)
  · rw [show factor a z - 1 = first a z*(second a (step a z)-1)+(first a z-1) by
      unfold factor; ring]
    apply (norm_add_le ..).trans
    rw [norm_mul]
    linarith [mul_le_mul hh (hg.trans he) (norm_nonneg _) (by norm_num)]
  refine (turn g.shape hz hw g.high g.fine).2.trans ?_
  rw [neg_div,neg_le_neg_iff]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_right g.fit hs.le]

end LeanLibrary.BackwardProgress
