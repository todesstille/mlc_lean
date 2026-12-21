module

public import LeanLibrary.ComplexDynamics.Surgery.Plane
import TauCeti.Analysis.Complex.Sqrt

/-! Transferring a relative distance estimate to an infinitesimal dilatation bound. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

def Ratio (r : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ x y z : ℂ, ‖z-x‖ < r * ‖y-x‖ → ‖f z-f x‖ ≤ ‖f y-f x‖/2

theorem Ratio.derivative (h : Ratio r f) {D : ℂ →L[ℝ] ℂ}
    (hd : HasFDerivAt f D x) (hr : 0 < r) (hy : y ≠ 0) :
    r * ‖D (I*y)‖ ≤ ‖D y‖ := by
  let z := (r/2) • (I*y)
  have hz : ‖z‖ < r*‖y‖ := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by positivity),
      norm_mul,norm_I,one_mul]
    exact mul_lt_mul_of_pos_right (half_lt_self hr) (norm_pos_iff.mpr hy)
  have ht : ‖D z‖ ≤ ‖D y‖ / 2 := by
    apply le_of_tendsto_of_tendsto ((hd.hasLineDerivAt z).tendsto_slope_zero_right.norm)
      ((hd.hasLineDerivAt y).tendsto_slope_zero_right.norm.div_const 2)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hu : 0 < t := ht
    have ha := h x (x + t • y) (x + t • z) (by
      rw [add_sub_cancel_left,add_sub_cancel_left,norm_smul t z,norm_smul t y,mul_left_comm r]
      exact mul_lt_mul_of_pos_left hz (norm_pos_iff.mpr hu.ne'))
    simp only [norm_smul]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)
  unfold z at ht
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity)] at ht
  linarith

theorem Ratio.dilatation (h : Ratio r f) (hr : 0 < r) (hr' : r ≤ 1)
    (hd : HasFDerivAt f (wirtingerPartsCLM a b) x) (ho : ‖b‖ ≤ ‖a‖) :
    ‖b‖ ≤ (1-r)*‖a‖ := by
  by_cases hb : b = 0
  · rw [hb,norm_zero]
    exact mul_nonneg (sub_nonneg.mpr hr') (norm_nonneg _)
  have ha := (norm_pos_iff.mpr hb).trans_le ho
  let y := Complex.sqrt (-b/a)
  have he : y^2 * a = -b := by
    rw [show y^2 = -b/a from Complex.sq_sqrt _,div_mul_cancel₀ _ (norm_pos_iff.mp ha)]
  have he' := congrArg norm he
  rw [norm_mul,norm_pow,norm_neg] at he'
  have hy : y ≠ 0 := by
    intro h'
    rw [h',norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at he'
    exact hb (norm_eq_zero.mp he'.symm)
  have hl := h.derivative hd hr hy
  let D := wirtingerPartsCLM a b
  have hn : D y * y = ((‖y‖:ℂ)^2 - 1)*b := by
    simp only [D,wirtingerPartsCLM_apply,smul_eq_mul]
    linear_combination he + b * (Complex.conj_mul' y)
  have hp : D (I*y) * y = -I * (((‖y‖:ℂ)^2 + 1)*b) := by
    simp only [D,wirtingerPartsCLM_apply,smul_eq_mul,map_mul,conj_I]
    linear_combination I * he - I*b * (Complex.conj_mul' y)
  have ht : ‖y‖^2 ≤ 1 := le_of_mul_le_mul_right (by rw [he',one_mul]; exact ho) ha
  have hu : r * ‖D (I*y) * y‖ ≤ ‖D y * y‖ := by
    rw [norm_mul,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)
  rw [hp,hn,norm_mul,norm_neg,norm_I,one_mul,norm_mul,norm_mul,
    ← ofReal_pow,← ofReal_one,← ofReal_add,← ofReal_sub,norm_real,norm_real,
    Real.norm_of_nonneg (by positivity),Real.norm_of_nonpos (sub_nonpos.mpr ht)] at hu
  rw [← mul_assoc] at hu
  have hu' := le_of_mul_le_mul_right hu (norm_pos_iff.mpr hb)
  rw [← he']
  apply mul_le_mul_of_nonneg_right _ ha.le
  nlinarith [mul_nonneg hr.le (sq_nonneg ‖y‖)]

end LeanLibrary.Tuning
