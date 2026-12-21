module

public import LeanLibrary.ComplexDynamics.AbelSeam.Contour

/-! The jump of the normalized transform is a nonzero constant times the datum. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSeam

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.LogarithmicRotation

variable {z w : ℂ} {a b t B M : ℝ} {g f : ℂ → ℂ}

theorem left_ok : |-(1/4:ℝ)| ≤ 1/4 := by norm_num
theorem right_ok : |(1/4:ℝ)| ≤ 1/4 := by norm_num

theorem Data.transform_analytic (h : Data g M) (ha : |a| ≤ 1/4) :
    AnalyticOnNhd ℂ (transform a g) (pane a) := by
  obtain ⟨B,hB⟩ : ∃ B, GoodBound B := kernel_estimate
  exact DifferentiableOn.analyticOnNhd (fun _ hz =>
    (transform_deriv ha hz hB (h.line ha) (h.on_line ha)).1.differentiableWithinAt) (pane_open a)

theorem Data.sub (h : Data g M) {N : ℝ} (hf : Data f N) :
    Data (fun z => g z - f z) (M+N) :=
  ⟨h.analytic.sub hf.analytic,fun _ hz => (norm_sub_le _ _).trans
    (add_le_add (h.bound _ hz) (hf.bound _ hz))⟩

theorem transform_sub (h : Data g M) {N : ℝ} (hf : Data f N)
    (ha : |a| ≤ 1/4) (hz : z ∈ pane a) :
    transform a (fun x => g x - f x) z = transform a g z - transform a f z := by
  simp only [transform,sub_mul,integral_sub (h.integrable ha hz) (hf.integrable ha hz)]

theorem transform_period (a : ℝ) (g : ℂ → ℂ) (z : ℂ) : transform a g (z+1) = transform a g z := by
  simp only [transform,diffKernel,add_sub_right_comm z 1,kernel_shift]

theorem overlap (h : Data g M) (hl : z ∈ pane (-(1/4))) (hr : z ∈ pane (1/4)) :
    transform (1/4) g z = transform (-(1/4)) g z := by
  apply move_line (f := fun w => g w * diffKernel z w) h hl (Or.inr hr) _ (fun _ _ _ => rfl)
  intro w hw
  change |w.re| ≤ 1/4 at hw
  have hh : z ∈ pane w.re := by
    obtain ⟨_,hu⟩ := hl
    obtain ⟨hl',_⟩ := hr
    obtain ⟨h₁,h₂⟩ := abs_le.mp hw
    constructor <;> linarith
  have aux {x : ℂ} (hx : x ∈ pane w.re) :
      DifferentiableAt ℂ (fun u => kernel (x-u)) w := by
    have hu := (pane_analytic hx w.im).differentiableAt
    rw [vertical,re_add_im] at hu
    exact hu.comp w ((differentiableAt_const _).sub differentiableAt_id)
  exact (h.analytic _ (closed_sub hw)).differentiableAt.mul
    ((aux hh).sub (aux (midpoint_mem hw)))

def core : Set ℂ := {z | |z.re| < 3/16}

theorem core_panes (hz : z ∈ core) : z ∈ pane (-(1/4)) ∧ z+1 ∈ pane (1/4) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (show |z.re| < 3/16 from hz)
  simp only [pane,mem_ofPred_eq,add_re,one_re]
  constructor <;> constructor <;> linarith

theorem zero_jump (h : Data g M) (hz : z ∈ core) (he : g z = 0) :
    transform (1/4) g (z+1) = transform (-(1/4)) g z := by
  let L : ℂ → ℂ := fun u => turn (z-u)
  have hl (u : ℂ) : AnalyticAt ℂ L u :=
    (turn_jet.1 _ (mem_univ _)).comp (f := fun y => z-y) (analyticAt_const.sub analyticAt_id)
  have hL : L z = 1 := by simp [L,turn_jet.2.1]
  have aux (w : ℂ) (hw : w ∈ closedSeam) (hne : w ≠ z) : L w ≠ 1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (show |w.re| ≤ 1/4 from hw)
    obtain ⟨h₃,h₄⟩ := abs_lt.mp (show |z.re| < 3/16 from hz)
    exact turn_ne (by rw [sub_re]; linarith) (by rw [sub_re]; linarith) (sub_ne_zero.mpr hne.symm)
  rw [transform_period]
  apply move_line (f := fun w => dslope g z w / dslope L z w - g w * kernel (midpoint-w))
    h (core_panes hz).1 (Or.inl (core_panes hz).2)
  · intro w hw
    have hn : dslope L z w ≠ 0 := by
      by_cases hwz : w = z
      · rw [hwz,dslope_same]
        have hd : HasDerivAt L (-kappa) z := by
          have hh := (turn_deriv (z-z)).comp z ((hasDerivAt_id' z).const_sub z)
          simpa [L,Function.comp_def,turn_jet.2.1] using! hh
        exact hd.deriv.trans_ne (neg_ne_zero.mpr kappa_size.2.2)
      rw [dslope_of_ne _ hwz,slope_def_field,hL]
      exact div_ne_zero (sub_ne_zero.mpr (aux w hw hwz)) (sub_ne_zero.mpr hwz)
    have hg := h.analytic w (closed_sub hw)
    have hk := pane_analytic (midpoint_mem (show |w.re| ≤ 1/4 from hw)) w.im
    rw [vertical,re_add_im] at hk
    exact ((hg.dslope _).differentiableAt.div ((hl w).dslope _).differentiableAt hn).sub
      (hg.differentiableAt.mul (hk.differentiableAt.comp w (f := fun u => midpoint-u)
        ((differentiableAt_const _).sub differentiableAt_id)))
  · intro w hw hwz
    rw [dslope_of_ne _ hwz,dslope_of_ne _ hwz,slope_def_field,slope_def_field,he,hL,sub_zero,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr hwz)]
    simp only [diffKernel,kernel,L,mul_sub,div_eq_mul_inv]

def jump (z : ℂ) := transform (1/4) (fun _ => 1) (z+1) - transform (-(1/4)) (fun _ => 1) z

theorem data_const (b : ℂ) : Data (fun _ => b) ‖b‖ :=
  ⟨fun _ _ => analyticAt_const,fun _ _ => le_rfl⟩

theorem variable_jump (h : Data g M) (hz : z ∈ core) :
    transform (1/4) g (z+1) - transform (-(1/4)) g z = g z * jump z := by
  have ht := zero_jump (h.sub (data_const (g z))) hz (sub_self _)
  rw [transform_sub h (data_const (g z)) right_ok (core_panes hz).2,
    transform_sub h (data_const (g z)) left_ok (core_panes hz).1] at ht
  simp only [jump,transform,one_mul,integral_const_mul] at ht ⊢
  linear_combination ht

def gap (z : ℂ) (t : ℝ) :=
  kernel (z - vertical (1/4) t) - kernel (z - vertical (-(1/4)) t)

private theorem jump_formula (hz : z ∈ core) :
    jump z = ∫ t : ℝ, gap z t - gap midpoint t := by
  rw [jump,transform,transform,← integral_sub ((data_const 1).integrable right_ok (core_panes hz).2)
    ((data_const 1).integrable left_ok (core_panes hz).1)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [gap,diffKernel,one_mul,add_sub_right_comm z 1,kernel_shift]
  ring

private theorem mid_right (t : ℝ) : midpoint - vertical (1/4) t = 0 - vertical (-(1/4)) t := by
  unfold midpoint vertical; push_cast; ring

theorem gap_midpoint (t : ℝ) : gap midpoint t = -gap 0 t := by
  have f : midpoint - vertical (-(1/4)) t = 0 - vertical (1/4) t + 1 := by
    unfold midpoint vertical; push_cast; ring
  rw [gap,mid_right,f,kernel_shift,gap,neg_sub]

theorem gap_integrable (hz : z ∈ core) : Integrable (gap z) := by
  have hi := (data_const 1).integrable right_ok (core_panes hz).2
  have hj := (data_const 1).integrable left_ok (core_panes hz).1
  have h0 := (data_const 1).integrable right_ok (core_panes (z := 0) (by norm_num [core])).2
  have hg : Integrable (gap 0) := by
    simpa only [gap,diffKernel,one_mul,add_sub_right_comm (0:ℂ) 1,kernel_shift,
      mid_right] using! h0
  apply ((hi.sub hj).sub hg).congr
  refine ae_of_all _ fun t => ?_
  have h := gap_midpoint t
  simp only [Pi.sub_apply,gap,diffKernel,one_mul,add_sub_right_comm z 1,kernel_shift] at h ⊢
  linear_combination -h

theorem core_zero : (0:ℂ) ∈ core := by norm_num [core]

private theorem jump_axis (hz : z.re = 0) : jump z = jump 0 := by
  have hc : z ∈ core := by norm_num [core,hz]
  have hs : gap z = fun t => gap 0 (t-z.im) := by
    funext t
    have hu (a : ℝ) : z-vertical a t = 0-vertical a (t-z.im) := by
      apply Complex.ext <;> simp [hz]
    rw [gap,hu,hu,gap]
  have hg : Integrable (gap midpoint) := by
    rw [show gap midpoint = -(gap 0) from funext gap_midpoint]
    exact (gap_integrable core_zero).neg
  rw [jump_formula hc,jump_formula core_zero,integral_sub (gap_integrable hc) hg,
    integral_sub (gap_integrable core_zero) hg,hs,integral_sub_right_eq_self]

theorem jump_constant (hz : z ∈ core) : jump z = jump 0 := by
  have ha : AnalyticOnNhd ℂ jump core := by
    intro w hw
    obtain ⟨hl,hr⟩ := core_panes hw
    have hp := (data_const 1).transform_analytic right_ok _ hr
    exact (hp.comp (f := fun x => x+1) (analyticAt_id.add analyticAt_const)).sub
      ((data_const 1).transform_analytic left_ok _ hl)
  have hc : Convex ℝ core := by
    rw [show core = {x : ℂ | -(3/16) < x.re} ∩ {x : ℂ | x.re < 3/16} from
      Set.ext fun w => abs_lt (a := w.re) (b := 3/16)]
    exact (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have ht : Tendsto (vertical 0) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hcont : Continuous (vertical 0) := by unfold vertical; fun_prop
      simpa [vertical] using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun he => ht (show t = 0 from by rw [← vertical_im 0 t,show vertical 0 t = 0 from he,zero_im])
  exact ha.eqOn_of_preconnected_of_frequently_eq (g := fun _ => jump 0) (fun _ _ => analyticAt_const)
    hc.isPreconnected core_zero (ht.frequently (Frequently.of_forall fun _ => jump_axis (vertical_re _ _))) hz

theorem jump_ne : jump 0 ≠ 0 := by
  have hl (t : ℝ) : 0 < (gap 0 t).im := by
    have hi (a : ℝ) :
        (turn (0 - vertical a t)).im = Real.exp (kappa * (0 - vertical a t)).re * Real.sin (-(2 * Real.pi * a)) := by
      rw [turn,Complex.exp_im]
      congr 2
      simp [kappa]
    have h₁ : (turn (0 - vertical (1/4) t)).im < 0 := by
      rw [hi,show -(2 * Real.pi * (1/4)) = -(Real.pi/2) by ring,Real.sin_neg,Real.sin_pi_div_two]
      simpa using Real.exp_pos (kappa * (0 - vertical (1/4) t)).re
    have h₂ : 0 < (turn (0 - vertical (-(1/4)) t)).im := by
      rw [hi,show -(2 * Real.pi * -(1/4)) = Real.pi/2 by ring,Real.sin_pi_div_two,mul_one]
      exact Real.exp_pos _
    have h₃ : ∀ u : ℂ, u.im ≠ 0 → 0 < normSq (u-1) := fun u hu =>
      normSq_pos.mpr (sub_ne_zero.mpr (by rintro rfl; exact hu one_im))
    simp only [gap,kernel,sub_im,inv_im,one_im,sub_zero]
    exact sub_pos.mpr (lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos h₂) (h₃ _ h₂.ne'))
      (div_pos (neg_pos.mpr h₁) (h₃ _ h₁.ne)))
  have ht : Continuous (gap 0) := by
    have he := diffKernel_continuous right_ok (core_panes core_zero).2
    simpa only [gap,diffKernel,add_sub_right_comm (0:ℂ) 1,kernel_shift,mid_right] using! he
  have hi := gap_integrable core_zero
  have hp := integral_pos_of_integrable_nonneg_ne_zero (imCLM.continuous.comp ht)
    (imCLM.integrable_comp hi) (fun t => (hl t).le) (hl 0).ne'
  simp only [Function.comp_def,imCLM.integral_comp_comm hi] at hp
  rw [jump_formula core_zero]
  simp only [gap_midpoint,sub_neg_eq_add,integral_add hi hi]
  intro he
  have hn := congrArg imCLM he
  rw [map_add,map_zero] at hn
  linarith

end LeanLibrary.AbelSeam
