module

public import LeanLibrary.ComplexDynamics.RepellingSheet.Sector

/-! The inverse of Q lies outside the unit circle and the two auxiliary disks. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingSheet

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

/-- Exterior chart on the two-sheeted domain. -/
def exterior (u : ℂ) := (1+root u)/(1-root u)

theorem den (hu : u ∈ base) : 1-root u ≠ 0 := sub_ne_zero.mpr (root_ne hu).symm

theorem exterior_analytic : AnalyticOnNhd ℂ exterior base := fun _ hu =>
  (analyticAt_const.add (root_analytic _ hu)).div (analyticAt_const.sub (root_analytic _ hu))
    (den hu)

theorem exterior_add (hu : u ∈ base) : exterior u + 1 = 2/(1-root u) := by
  rw [exterior];have hn := den hu;field_simp;ring

theorem exterior_ne (hu : u ∈ base) : exterior u + 1 ≠ 0 := by
  rw [exterior_add hu];exact div_ne_zero (by norm_num) (den hu)

theorem exterior_product (hu : u ∈ base) :
    root u * (exterior u + 1) = exterior u - 1 := by
  rw [exterior_add hu,exterior]
  have hn := den hu;field_simp;ring

theorem exterior_parts (hu : u ∈ base) :
    (root u).re * ‖exterior u+1‖^2 = ‖exterior u‖^2-1 ∧
    (root u).im * ‖exterior u+1‖^2 = 2*(exterior u).im := by
  have he := congrArg (fun z => z * conj (exterior u+1)) (exterior_product hu)
  simp only [mul_assoc,mul_conj] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,sub_re,sub_im,one_re,one_im,conj_re,
    conj_im,add_re,add_im] at hr hi
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,normSq_apply (exterior u)]
  constructor <;> linarith

theorem outside (hu : u ∈ base) : 1 < ‖exterior u‖ := by
  have he := mul_pos (root_argument hu).1 (sq_pos_of_pos (norm_pos_iff.mpr (exterior_ne hu)))
  rw [(exterior_parts hu).1] at he
  nlinarith [norm_nonneg (exterior u)]

/-- Equivalently, the exterior point avoids the two closed disks with
centers ±i/√3 and radius 2/√3. -/
theorem disks (hu : u ∈ base) : 4*(exterior u).im^2 < 3*(‖exterior u‖^2-1)^2 := by
  have hh := mul_lt_mul_of_pos_right (root_argument hu).2
    (sq_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (exterior_ne hu))))
  rw [mul_assoc 3,← mul_pow,← mul_pow,(exterior_parts hu).1,(exterior_parts hu).2] at hh
  linarith

theorem exterior_model (hu : u ∈ base) : L (exterior u) = pre u := by
  have ht := root_sq u
  rw [L,add_comm 1,exterior_add hu,exterior]
  have hn := den hu
  field_simp
  linear_combination 4*ht

theorem exterior_injective : InjOn exterior base := by
  intro u hu v hv he
  apply pre_injective hu hv
  rw [← exterior_model hu,← exterior_model hv,he]

theorem exterior_equation (hu : u ∈ base) : Q (exterior u) = -4/u^2 := by
  rw [← model_identity (outside hu),exterior_model hu,pre_equation hu]

theorem primary_small (hu : 0 < u.re) : ‖pre u‖ ≤ 9/4 * ‖u‖^2 := by
  have hh : 2/3 ≤ ‖1+pre u‖ := by
    have hr := re_le_norm (1+pre u)
    rw [add_re,one_re] at hr
    linarith [primary hu]
  have ht := congrArg norm (pre_equation (Or.inl hu))
  rw [model,norm_mul,norm_pow,norm_pow] at ht
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hh 2)
    (norm_nonneg (pre u))]

theorem exterior_large (hv : v ∈ base) : 1 ≤ ‖pre v‖ * ‖exterior v‖ := by
  have hn := outside hv
  have hm := norm_add_le (exterior v) 1
  rw [norm_one] at hm
  have ht := exterior_ne hv
  rw [← exterior_model hv,L,add_comm 1,norm_div,norm_mul,norm_neg,norm_ofNat,norm_pow,
    div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr ht))]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hm 2]

theorem primary_large (hu : 0 < u.re) (hh : ‖u‖^2 ≤ 4/266) : 29 < ‖exterior u‖ := by
  have ht : ‖pre u‖ ≤ 9/266 := by linarith [primary_small hu]
  linarith [exterior_large (Or.inl hu),mul_le_mul_of_nonneg_right ht (norm_nonneg (exterior u))]

end LeanLibrary.RepellingSheet
