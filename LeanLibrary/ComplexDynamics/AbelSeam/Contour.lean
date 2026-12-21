module

public import LeanLibrary.ComplexDynamics.AbelSeam.Vertical

/-! Moving a vertical line across the seam when the singularity is removable. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSeam

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.LogarithmicRotation

variable {z w : ℂ} {a b t B M : ℝ} {g f : ℂ → ℂ}

def seam : Set ℂ := {w | |w.re| < 1/3}

def closedSeam : Set ℂ := {w | |w.re| ≤ 1/4}

structure Data (g : ℂ → ℂ) (M : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ g seam
  bound : ∀ w ∈ seam, ‖g w‖ ≤ M

theorem closed_sub : closedSeam ⊆ seam :=
  fun _ hw => lt_of_le_of_lt hw (by norm_num : (1:ℝ)/4 < 1/3)

theorem Data.nonneg (h : Data g M) : 0 ≤ M :=
  (norm_nonneg _).trans (h.bound 0 (by norm_num [seam]))

theorem Data.line (h : Data g M) (ha : |a| ≤ 1/4) : Continuous fun t => g (vertical a t) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h.analytic _ (closed_sub (show vertical a t ∈ closedSeam by simpa [closedSeam] using ha))).continuousAt.comp
      (f := vertical a) (by unfold vertical; fun_prop)

theorem Data.on_line (h : Data g M) (ha : |a| ≤ 1/4) (t : ℝ) : ‖g (vertical a t)‖ ≤ M :=
  h.bound _ (closed_sub (show vertical a t ∈ closedSeam by simpa [closedSeam] using ha))

theorem Data.integrable (h : Data g M) (ha : |a| ≤ 1/4) (hz : z ∈ pane a) :
    Integrable fun t => g (vertical a t) * diffKernel z (vertical a t) :=
  line_integrable ha hz (h.line ha) (h.on_line ha)

private theorem far_top (z : ℂ) :
    Tendsto (fun w : ℂ => kernel (z - w)) (comap im atTop) (𝓝 0) := by
  have hh : Tendsto (fun w : ℂ => ‖turn (z-w)‖) (comap im atTop) atTop := by
    simp only [turn_norm,sub_im]
    simp only [sub_eq_add_neg]
    exact Real.tendsto_exp_atTop.comp ((tendsto_atBot_add_const_left _ z.im
      (tendsto_neg_atTop_atBot.comp (tendsto_comap (f := im)))).const_mul_atBot_of_neg (show -(2 * Real.pi) < 0 by linarith [Real.pi_pos]))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [kernel,norm_inv]
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono ?_ (tendsto_atTop_add_const_left _ (-‖(1:ℂ)‖) hh))
  intro w
  linarith [norm_sub_norm_le (turn (z-w)) 1]

private theorem far_bottom (z : ℂ) :
    Tendsto (fun w : ℂ => kernel (z - w)) (comap im atBot) (𝓝 (-1)) := by
  have hh : Tendsto (fun w : ℂ => turn (z-w)) (comap im atBot) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [turn_norm,sub_im]
    simp only [sub_eq_add_neg]
    exact Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_left _ z.im
      (tendsto_neg_atBot_atTop.comp (tendsto_comap (f := im)))).const_mul_atTop_of_neg (show -(2 * Real.pi) < 0 by linarith [Real.pi_pos]))
  simpa only [zero_sub,inv_neg,inv_one] using! (hh.sub_const 1).inv₀ (by simp)

theorem diffKernel_far (z : ℂ) :
    Tendsto (diffKernel z) (comap im atTop) (𝓝 0) ∧
    Tendsto (diffKernel z) (comap im atBot) (𝓝 0) :=
  ⟨by simpa only [sub_self] using! (far_top z).sub (far_top midpoint),
    by simpa only [sub_self] using! (far_bottom z).sub (far_bottom midpoint)⟩

private theorem horizontal {l : Filter ℝ} (hd : Tendsto (diffKernel z) (comap im l) (𝓝 0))
    (h : Data g M) (he : ∀ w ∈ closedSeam, w ≠ z → f w = g w * diffKernel z w)
    (ht : ∀ᶠ t in l, t ≠ z.im) :
    Tendsto (fun t => ∫ x : ℝ in -(1/4)..1/4, f (vertical x t)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm := h.nonneg
  have hh := eventually_comap.mp (hd.eventually
    (Metric.ball_mem_nhds _ (show 0 < ε/(M+1) by positivity)))
  filter_upwards [hh,ht] with t hs ht'
  rw [dist_zero_right]
  have hb (x : ℝ) (hx : x ∈ uIoc (-(1/4):ℝ) (1/4)) : ‖f (vertical x t)‖ ≤ ε := by
    rw [uIoc_of_le (by norm_num)] at hx
    have hw : vertical x t ∈ closedSeam := by
      simpa only [closedSeam,mem_ofPred_eq,vertical_re,abs_le] using And.intro hx.1.le hx.2
    rw [he _ hw (fun e => ht' (by rw [← e,vertical_im])),norm_mul]
    have hn := mem_ball_zero_iff.mp (hs (vertical x t) (vertical_im x t))
    exact (mul_le_mul_of_nonneg_right ((h.bound _ (closed_sub hw)).trans (by linarith : M ≤ M+1))
      (norm_nonneg _)).trans (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hn |>.le)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_lt
    (by norm_num; linarith)

/-- A possible pole of the kernel is removed in f. No extension of
the datum past the outer edges of the open seam is needed. -/
theorem move_line (h : Data g M) (hl : z ∈ pane (-(1/4))) (hr : z + 1 ∈ pane (1/4) ∨ z ∈ pane (1/4))
    (hf : ∀ w ∈ closedSeam, DifferentiableAt ℂ f w)
    (he : ∀ w ∈ closedSeam, w ≠ z → f w = g w * diffKernel z w) :
    transform (1/4) g z = transform (-(1/4)) g z := by
  have hm : |-(1/4:ℝ)| ≤ 1/4 := by norm_num
  have hp : |(1/4:ℝ)| ≤ 1/4 := by norm_num
  have aux {a : ℝ} {u : ℂ} (hu : u ∈ pane a) :
      u.re ≠ a ∧ u.re ≠ a+1 := by
    obtain ⟨hl,hh⟩ := hu
    constructor <;> linarith
  have hline {a : ℝ} (ha : |a| ≤ 1/4) (hz : z.re ≠ a) :
      (fun t => f (vertical a t)) = fun t => g (vertical a t) * diffKernel z (vertical a t) := by
    ext1 t
    exact he _ (by simpa [closedSeam] using ha)
      (fun e => hz (by rw [← e,vertical_re]))
  have hi := h.integrable hm hl
  have hj : Integrable fun t => g (vertical (1/4) t) * diffKernel z (vertical (1/4) t) := by
    rcases hr with hr'|hr'
    · simpa only [diffKernel,add_sub_right_comm z 1,kernel_shift] using h.integrable hp hr'
    exact h.integrable hp hr'
  have hn : z.re ≠ 1/4 := by
    rcases hr with hr'|hr'
    · have hh := (aux hr').2
      simpa using hh
    exact (aux hr').1
  have h₁ := horizontal (diffKernel_far z).2 h he (eventually_lt_atBot _ |>.mono fun _ ht => ht.ne)
  have h₂ := horizontal (diffKernel_far z).1 h he (eventually_gt_atTop _ |>.mono fun _ ht => ht.ne')
  have ha := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have hb := intervalIntegral_tendsto_integral hj tendsto_neg_atTop_atBot tendsto_id
  have hx := (((h₁.comp tendsto_neg_atTop_atBot).sub h₂).add (hb.const_smul I)).sub (ha.const_smul I)
  have heq : 0 - (0:ℂ) + I • transform (1/4) g z - I • transform (-(1/4)) g z = 0 := by
    apply tendsto_nhds_unique hx
    apply tendsto_const_nhds.congr'
    filter_upwards with t
    have hd := integral_boundary_rect_eq_zero_of_differentiableOn f (vertical (-(1/4)) (-t))
      (vertical (1/4) t) (fun w hw => (hf w (by
        rw [mem_reProdIm,vertical_re,vertical_re,uIcc_of_le (by norm_num)] at hw
        exact abs_le.mpr hw.1)).differentiableWithinAt)
    simp only [vertical_re,vertical_im] at hd
    rw [← hline hp hn,← hline hm (aux hl).1]
    exact hd.symm
  simpa [smul_eq_mul,sub_eq_zero,I_ne_zero] using heq

end LeanLibrary.AbelSeam
