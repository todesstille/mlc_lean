module

public import LeanLibrary.ComplexDynamics.AbelSeam.Kernel

/-! Vertical Cauchy transforms with one subtraction at the middle of the cylinder. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSeam

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.LogarithmicRotation

variable {z w : ℂ} {a b t B M : ℝ} {g f : ℂ → ℂ}

def vertical (a t : ℝ) : ℂ := a + t * I

@[simp] theorem vertical_re (a t : ℝ) : (vertical a t).re = a := by simp [vertical]
@[simp] theorem vertical_im (a t : ℝ) : (vertical a t).im = t := by simp [vertical]

def pane (a : ℝ) : Set ℂ := {z | a + 1/16 < z.re ∧ z.re < a + 15/16}

def midpoint : ℂ := 1/2

def diffKernel (z w : ℂ) := kernel (z-w) - kernel (midpoint-w)

def transform (a : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, g (vertical a t) * diffKernel z (vertical a t)

def GoodBound (B : ℝ) : Prop :=
  0 < B ∧ ∀ z : ℂ, 1/16 ≤ |z.re| → |z.re| ≤ 15/16 →
    ‖deriv kernel z‖ ≤ B * decay z.im

theorem pane_open (a : ℝ) : IsOpen (pane a) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem pane_convex (a : ℝ) : Convex ℝ (pane a) :=
  (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)

theorem midpoint_mem (ha : |a| ≤ 1/4) : midpoint ∈ pane a := by
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  constructor <;> norm_num [midpoint,div_ofNat_re] <;> linarith

theorem pane_analytic (hz : z ∈ pane a) (t : ℝ) : AnalyticAt ℂ kernel (z - vertical a t) := by
  obtain ⟨hl,hu⟩ := hz
  have hn : 0 < (z - vertical a t).re := by simp; linarith
  have ht := turn_ne (by linarith : -1 < (z - vertical a t).re)
    (by simp; linarith) (fun h => by rw [h] at hn; simp at hn)
  exact ((turn_jet.1 _ (mem_univ _)).sub analyticAt_const).inv (sub_ne_zero.mpr ht)

theorem pane_estimate (hB : GoodBound B) (hz : z ∈ pane a) (t : ℝ) :
    ‖deriv kernel (z - vertical a t)‖ ≤ B * decay (t-z.im) := by
  have hs : decay (t-z.im) = decay (z - vertical a t).im := by simp [decay,abs_sub_comm t]
  rw [hs]
  obtain ⟨hl,hu⟩ := hz
  apply hB.2 <;> rw [sub_re,vertical_re,abs_of_pos (by linarith)] <;> linarith

theorem diffKernel_continuous (ha : |a| ≤ 1/4) (hz : z ∈ pane a) :
    Continuous (fun t => diffKernel z (vertical a t)) := by
  have aux {w : ℂ} (hw : w ∈ pane a) : Continuous (fun t => kernel (w - vertical a t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (pane_analytic hw t).continuousAt.comp (f := fun t => w - vertical a t) (by unfold vertical; fun_prop)
  exact (aux hz).sub (aux (midpoint_mem ha))

theorem diffKernel_integrable (ha : |a| ≤ 1/4) (hz : z ∈ pane a) :
    Integrable (fun t => diffKernel z (vertical a t)) := by
  obtain ⟨B,hB⟩ : ∃ B, GoodBound B := kernel_estimate
  let L := |z.im| + 1
  let S := pane a ∩ ({u : ℂ | -L < u.im} ∩ {u : ℂ | u.im < L})
  have hs : Convex ℝ S := (pane_convex a).inter
    ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have hm : midpoint ∈ S := by
    refine ⟨midpoint_mem ha,?_⟩
    constructor <;> simp [midpoint,L] <;> linarith [abs_nonneg z.im]
  have hi : z ∈ S := ⟨hz,abs_lt.mp (show |z.im| < L by unfold L; linarith)⟩
  refine ((decay_integrable.const_mul (Real.exp L)).const_mul B |>.mul_const ‖z-midpoint‖).mono'
    (diffKernel_continuous ha hz).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  let f := fun u => kernel (u - vertical a t)
  have he (u) (hu : u ∈ S) : HasDerivAt f (deriv kernel (u - vertical a t)) u := by
    simpa using! (pane_analytic hu.1 t).differentiableAt.hasDerivAt.comp u
      ((hasDerivAt_id' u).sub_const (vertical a t))
  apply Convex.norm_image_sub_le_of_norm_deriv_le (f := f)
    (fun u hu => (he u hu).differentiableAt) _ hs hm hi
  intro u hu
  rw [(he u hu).deriv]
  exact (pane_estimate hB hu.1 t).trans (mul_le_mul_of_nonneg_left
    ((decay_translate t u.im).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (show |u.im| < L from abs_lt.mpr ⟨hu.2.1,hu.2.2⟩).le) (decay_pos _).le)) hB.1.le)

theorem line_integrable (ha : |a| ≤ 1/4) (hz : z ∈ pane a)
    (hg : Continuous fun t => g (vertical a t)) (hb : ∀ t, ‖g (vertical a t)‖ ≤ M) :
    Integrable fun t => g (vertical a t) * diffKernel z (vertical a t) :=
  (diffKernel_integrable ha hz).bdd_mul hg.aestronglyMeasurable (ae_of_all _ hb)

/-- Differentiation removes the subtraction. Integrating the translated
majorant gives the same bound at every height. -/
theorem transform_deriv (ha : |a| ≤ 1/4) (hz : z ∈ pane a) (hB : GoodBound B)
    (hg : Continuous fun t => g (vertical a t)) (hb : ∀ t, ‖g (vertical a t)‖ ≤ M) :
    DifferentiableAt ℂ (transform a g) z ∧
    ‖deriv (transform a g) z‖ ≤ M * (B * ∫ t : ℝ, decay t) := by
  let F := fun (x : ℂ) (t : ℝ) => g (vertical a t) * diffKernel x (vertical a t)
  let D := fun (x : ℂ) (t : ℝ) => g (vertical a t) * deriv kernel (x - vertical a t)
  have he (x) (hx : x ∈ pane a) (t : ℝ) :
      HasDerivAt (fun y => F y t) (D x t) x := by
    have hh := (pane_analytic hx t).differentiableAt.hasDerivAt.comp x
      ((hasDerivAt_id' x).sub_const (vertical a t))
    simpa [F,D,diffKernel,Function.comp_def] using!
      (hh.sub_const (kernel (midpoint - vertical a t))).const_mul (g (vertical a t))
  have hm : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have bound (x) (hx : x ∈ pane a) (t : ℝ) :
      ‖D x t‖ ≤ M * (B * decay (t-x.im)) := by
    unfold D
    rw [norm_mul]
    exact mul_le_mul (hb _) (pane_estimate hB hx t) (norm_nonneg _) hm
  let L := |z.im|+1
  have hn : {x ∈ pane a | |x.im| < L} ∈ 𝓝 z :=
    inter_mem ((pane_open a).mem_nhds hz)
      ((isOpen_lt continuous_im.abs continuous_const).mem_nhds (show |z.im| < L by unfold L; linarith))
  have hd : Continuous (D z) := by
    apply hg.mul
    exact continuous_iff_continuousAt.mpr fun t =>
      (pane_analytic hz t).deriv.continuousAt.comp (f := fun t => z - vertical a t) (by unfold vertical; fun_prop)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hn
    (Filter.eventually_of_mem ((pane_open a).mem_nhds hz) fun x hx =>
      (line_integrable ha hx hg hb).aestronglyMeasurable)
    (line_integrable ha hz hg hb) hd.aestronglyMeasurable
    (ae_of_all _ fun t x hx => (bound x hx.1 t).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((decay_translate t x.im).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2.le) (decay_pos t).le)) hB.1.le) hm))
    (((decay_integrable.const_mul (Real.exp L)).const_mul B).const_mul M)
    (ae_of_all _ fun t x hx => he x hx.1 t)
  have ht : HasDerivAt (transform a g) (∫ t, D z t) z := h.2
  refine ⟨ht.differentiableAt,?_⟩
  rw [ht.deriv,← integral_sub_right_eq_self (μ := volume) decay z.im,← integral_const_mul,
    ← integral_const_mul]
  exact norm_integral_le_of_norm_le (((decay_integrable.comp_sub_right z.im).const_mul B).const_mul M)
    (ae_of_all _ (bound z hz))

end LeanLibrary.AbelSeam
