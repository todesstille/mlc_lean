module

public import LeanLibrary.ComplexDynamics.SheetEscape.Result

/-! The reciprocal time coordinate on the primary sheet. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingFatou

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

/-- The reciprocal of the physical coordinate scaled for backward time. -/
def time (f : ℂ → ℂ) (u : ℂ) := (coeff f * u^2)⁻¹

def point (f : ℂ → ℂ) (w : ℂ) := Complex.sqrt ((coeff f * w)⁻¹)

def plane (R : ℝ) := {w : ℂ | R < w.re}

theorem disk_coeff (hf : f ∈ baseClass) : ‖2*coeff f - 5‖ ≤ 2 := by
  rw [coeff,← coefficient_identity hf]
  rcases hf with rfl|hf
  · have hD (z : ℂ) : deriv Qzero z = 1 + (27/8)*z := by
      change deriv (fun w : ℂ => w + (27/16)*w^2) z = _
      rw [deriv_fun_add differentiableAt_id ((differentiableAt_id.pow 2).const_mul _),
        deriv_id'',deriv_const_mul_field,((hasDerivAt_id' z).fun_pow 2).deriv]
      ring
    rw [funext hD,deriv_const_add,deriv_const_mul_field,deriv_id'',mul_one]
    norm_num
  · exact secondDeriv_disk f hf

theorem direction (hf : f ∈ baseClass) : 1.5 ≤ (coeff f).re ∧ |(coeff f).im| ≤ 1 := by
  have hr := (abs_le.mp ((abs_re_le_norm _).trans (disk_coeff hf))).1
  have hi := abs_le.mp ((abs_im_le_norm _).trans (disk_coeff hf))
  norm_num [mul_re,mul_im] at hr hi
  rw [abs_le]
  exact ⟨by linarith,by constructor <;> linarith⟩

theorem scale_clear (hf : f ∈ baseClass) (hw : 0 < w.re) :
    clear 0 (-4 * (coeff f*w)) := by
  let z := -4 * (coeff f*w)
  have he : z * conj (coeff f) = -4 * w * ↑(normSq (coeff f)) := by
    rw [← Complex.mul_conj];unfold z;ring
  have hn : (z * conj (coeff f)).re < 0 := by
    rw [he,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    apply mul_neg_of_neg_of_pos _ (Complex.normSq_pos.mpr (coeff_ne hf))
    norm_num [mul_re];linarith
  rw [mul_re,conj_re,conj_im] at hn
  change clear 0 z
  unfold clear
  by_contra! h
  have hd := direction hf
  have hs : 1 ≤ Real.sqrt 3 := by norm_num [Real.le_sqrt]
  have hx : |z.im| ≤ z.re := by linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg z.im)]
  have hi : |z.im*(coeff f).im| ≤ |z.im| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hd.2
  linarith [(abs_le.mp hi).1,mul_le_mul_of_nonneg_left hd.1 ((abs_nonneg _).trans hx),
    abs_nonneg z.im]

theorem scale_slit (hf : f ∈ baseClass) (hw : 0 < w.re) :
    (coeff f*w)⁻¹ ∈ slitPlane := by
  have hn : w ≠ 0 := by intro he;simp [he] at hw
  have hp := Complex.normSq_pos.mpr (mul_ne_zero (coeff_ne hf) hn)
  rw [mem_slitPlane_iff,inv_re,inv_im]
  by_cases hh : (coeff f*w).im = 0
  · have hs : 0 < (coeff f*w).re := by
      have hc := scale_clear hf hw
      rw [clear,mul_re,mul_im (-4),hh] at hc
      norm_num at hc
      rw [mul_re];linarith
    exact Or.inl (div_pos hs hp)
  · exact Or.inr (div_ne_zero (neg_ne_zero.mpr hh) hp.ne')

theorem point_sq (f : ℂ → ℂ) (w : ℂ) : point f w ^ 2 = (coeff f*w)⁻¹ :=
  Complex.sq_sqrt _

theorem point_time (hf : f ∈ baseClass) (w : ℂ) : time f (point f w) = w := by
  rw [time,point_sq,mul_inv (coeff f) w,← mul_assoc,mul_inv_cancel₀ (coeff_ne hf),one_mul,inv_inv]

theorem scale_project (hf : f ∈ baseClass) (u : ℂ) :
    project u = -4 * (coeff f * time f u) := by
  rw [time,mul_inv,← mul_assoc (coeff f),mul_inv_cancel₀ (coeff_ne hf),one_mul,
    project,div_eq_mul_inv]

theorem project_large (hf : f ∈ baseClass) (u : ℂ) :
    4 * (time f u).re ≤ ‖project u‖ := by
  rw [scale_project hf,norm_mul,norm_mul,norm_neg,norm_ofNat]
  have hs : 1 ≤ ‖coeff f‖ := (coefficient_bounds hf).1
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    (le_mul_of_one_le_left (norm_nonneg _) hs)) (by norm_num)

theorem point_mem (hf : f ∈ baseClass) (hw : 1 < w.re) : point f w ∈ X := by
  have hl := project_large hf (point f w)
  rw [point_time hf] at hl
  have hr : 0 < (point f w).re := (Complex.sqrt_re_pos_iff _).mpr (scale_slit hf (by linarith))
  refine ⟨?_,by linarith,?_,Or.inl hr⟩
  · intro hn;simp [hn] at hr
  · rw [scale_project hf,point_time hf]
    have he := scale_clear hf (show 0 < w.re by linarith)
    unfold clear at *;linarith

theorem point_analytic (hf : f ∈ baseClass) (hw : 0 < w.re) : AnalyticAt ℂ (point f) w := by
  have hn : w ≠ 0 := by intro he;simp [he] at hw
  have ha := differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane
  exact (ha _ (scale_slit hf hw)).comp (f := fun z => (coeff f * z)⁻¹)
    ((analyticAt_const.mul analyticAt_id).inv (mul_ne_zero (coeff_ne hf) hn))

theorem time_analytic (hf : f ∈ baseClass) (hu : u ∈ X) : AnalyticAt ℂ (time f) u :=
  (analyticAt_const.mul (analyticAt_id.pow 2)).inv (mul_ne_zero (coeff_ne hf) (pow_ne_zero 2 hu.1))

theorem time_point (hf : f ∈ baseClass) (hu : u ∈ X) (hh : 67 ≤ (time f u).re) :
    point f (time f u) = u := by
  have he : point f (time f u) ^ 2 = u^2 := by
    rw [point_sq,time,mul_inv (coeff f) (u^2),← mul_assoc,mul_inv_cancel₀ (coeff_ne hf),one_mul,inv_inv]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · exact he
  have hl := (primary_end hu (by linarith [project_large hf u])).1
  have hp : 0 < (point f (time f u)).re :=
    (Complex.sqrt_re_pos_iff _).mpr (scale_slit hf (by linarith))
  rw [he,neg_re] at hp
  linarith

end LeanLibrary.RepellingFatou
