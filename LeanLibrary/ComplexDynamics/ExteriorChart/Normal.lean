module

public import LeanLibrary.ComplexDynamics.ExteriorChart.Ellipse

/-! A normalized disk map using the full ellipse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorChart

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

/-- Reciprocal chart at the puncture, written without a pole at zero. -/
def P (t : ℂ) := 1.14 + 0.1 * t^2 - 0.18 * t
def param (t : ℂ) := -4 * t * P t / (t + P t)^2

def normal (φ : ℂ → ℂ) (t : ℂ) := (-1.14 / 4) * φ (param t)

theorem P_div (hn : t ≠ 0) : P t / t = J t := by
  unfold P J
  field_simp

theorem param_eq (hn : t ≠ 0) : param t = L (J t) := by
  rw [param, L, ← P_div hn, show 1 + P t / t = (t + P t) / t by
    rw [add_div,div_self hn]]
  rw [div_pow, div_div_eq_mul_div]
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  congr 1
  field_simp

theorem param_zero : param 0 = 0 := by simp [param]

theorem param_mem : MapsTo param (ball 0 1) domainV := by
  intro t ht
  by_cases hn : t = 0
  · rw [hn,param_zero]
    exact mem_insert _ _
  rw [param_eq hn]
  exact mem_insert_of_mem _ (mem_image_of_mem L (J_outside (mem_ball_zero_iff.mp ht) hn))

theorem param_ne (ht : ‖t‖ < 1) (hn : t ≠ 0) : param t ≠ 0 := by
  rw [param_eq hn, L]
  have h := ellipse_unit (J_outside ht hn)
  have he : 1 + J t ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at h
    exact h.false
  exact div_ne_zero (mul_ne_zero (by norm_num) (norm_pos_iff.mp (zero_lt_one.trans h)))
    (pow_ne_zero 2 he)

theorem param_inj : InjOn param (ball 0 1) := by
  intro t ht u hu he
  rw [mem_ball_zero_iff] at ht hu
  by_cases hn : t = 0
  · rw [hn,param_zero] at he
    exact hn.trans (by by_contra hb; exact param_ne hu (Ne.symm hb) he.symm)
  by_cases hm : u = 0
  · rw [hm,param_zero] at he
    exact (param_ne ht hn he).elim
  rw [param_eq hn,param_eq hm] at he
  exact J_inj ht hu hn hm (L_inj (ellipse_unit (J_outside ht hn))
    (ellipse_unit (J_outside hu hm)) he)

theorem param_diff : DifferentiableOn ℂ param (ball 0 1) := by
  intro t ht
  have hn : t + P t ≠ 0 := by
    by_cases h : t = 0
    · norm_num [h,P]
    intro he
    exact param_ne (mem_ball_zero_iff.mp ht) h (by simp [param,he])
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℂ P t := by unfold P; fun_prop
  unfold param
  fun_prop (disch := exact pow_ne_zero 2 hn)

theorem param_origin : HasDerivAt param (-4 / 1.14) 0 := by
  have hp : DifferentiableAt ℂ P 0 := by unfold P; fun_prop
  have hd := (((hasDerivAt_id' (0:ℂ)).const_mul (-4)).mul hp.hasDerivAt).div
    (((hasDerivAt_id' _).add hp.hasDerivAt).pow 2) (by norm_num [P])
  apply hd.congr_deriv
  norm_num [P]

theorem normal_schlicht (hφ : IsNormalizer φ) : IsSchlicht (normal φ) := by
  refine Complex.isSchlicht_iff.mpr ⟨(hφ.differentiableOn.comp param_diff param_mem).const_mul
    (-1.14 / 4), ?_, ?_, ?_⟩
  · intro t ht u hu he
    exact param_inj ht hu (hφ.injOn (param_mem ht) (param_mem hu)
      (mul_left_cancel₀ (by norm_num : (-1.14 / 4 : ℂ) ≠ 0) he))
  · simp [normal, param_zero, hφ.map_zero]
  · have h : HasDerivAt φ 1 (param 0) := by
      rw [param_zero]
      exact (differentiableAt_of_deriv_ne_zero
        (hφ.deriv_zero.trans_ne one_ne_zero)).hasDerivAt.congr_deriv hφ.deriv_zero
    change deriv (fun z => (-1.14 / 4 : ℂ) * (φ ∘ param) z) 0 = 1
    rw [((h.comp 0 param_origin).const_mul _).deriv]
    norm_num

end LeanLibrary.ExteriorChart
