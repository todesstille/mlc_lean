module

public import LeanLibrary.ComplexDynamics.ExteriorStep.Rational

/-! Explicit bounds near the critical sector and on the larger invariant half-planes. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorStep

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

theorem D_bound (ht : ‖t‖ ≤ r) :
    ‖D t‖ ≤ 49 + 75*r + 90*r^2 + 38*r^3 + 5*r^4 + r^5 := by
  unfold D
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl |>.trans ?_)
  simp only [norm_mul, norm_pow]
  norm_num
  gcongr

theorem E_bound (ht : ‖t‖ ≤ r) :
    ‖E t‖ ≤ 3/4 + 123*r + 16.5*r^2 + 35*r^3 + 3.25*r^4 := by
  unfold E
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl))
      le_rfl |>.trans ?_)
  simp only [norm_mul, norm_pow, norm_div]
  norm_num
  gcongr

theorem derivative_error (hu : 1 < ‖u‖) (hr : r < 1) (ht : ‖u⁻¹‖ ≤ r) :
    ‖1 - deriv Q u‖ ≤ r^2 * (49 + 75*r + 90*r^2 + 38*r^3 + 5*r^4 + r^5) / (1-r)^5 := by
  rw [D_eval hu,norm_div,norm_mul,norm_pow,norm_pow]
  have hr' := sub_pos.mpr hr
  have h : 1-r ≤ ‖1-u⁻¹‖ := by
    have := norm_sub_norm_le (1:ℂ) u⁻¹
    rw [norm_one] at this
    linarith
  have hr0 := (norm_nonneg _).trans ht
  gcongr
  exact D_bound ht

theorem value_error (hu : 3.25 < ‖u‖) (hr : 3.25 * r < 1) (ht : ‖u⁻¹‖ ≤ r) :
    ‖Q u - u - 10 - 49 / (u - 3.25)‖ ≤
      r^2 * (3/4 + 123*r + 16.5*r^2 + 35*r^3 + 3.25*r^4) / ((1-r)^4 * (1-3.25*r)) := by
  rw [E_eval hu,norm_div,norm_mul,norm_mul,norm_pow,norm_pow]
  have h₀ : 0 < 1-r := by linarith
  have h₁ := sub_pos.mpr hr
  have h : 1-r ≤ ‖1-u⁻¹‖ := by
    have := norm_sub_norm_le (1:ℂ) u⁻¹
    rw [norm_one] at this
    linarith
  have h' : 1-3.25*r ≤ ‖1-3.25*u⁻¹‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (3.25*u⁻¹)
    rw [norm_one,norm_mul,show ‖(3.25:ℂ)‖ = 3.25 by norm_num] at hh
    linarith
  have hr0 := (norm_nonneg _).trans ht
  gcongr
  exact E_bound ht

theorem outer_model (hu : 9.91 ≤ ‖u‖) :
    ‖1 - deriv Q u‖ ≤ 0.998 ∧ ‖Q u - u - 10 - 49 / (u - 3.25)‖ ≤ 0.311 := by
  have ht : ‖u⁻¹‖ ≤ 0.10092 := by
    rw [norm_inv, ← one_div,div_le_iff₀ (by linarith : 0 < ‖u‖)]
    linarith
  exact ⟨(derivative_error (by linarith) (by norm_num) ht).trans (by norm_num),
    (value_error (by linarith) (by norm_num) ht).trans (by norm_num)⟩

theorem inner_model (hu : 20.87 ≤ ‖u‖) :
    ‖1 - deriv Q u‖ ≤ 0.156 ∧ ‖Q u - u - 10 - 49 / (u - 3.25)‖ ≤ 0.023 := by
  have ht : ‖u⁻¹‖ ≤ 0.048 := by
    rw [norm_inv, ← one_div,div_le_iff₀ (by linarith : 0 < ‖u‖)]
    linarith
  exact ⟨(derivative_error (by linarith) (by norm_num) ht).trans (by norm_num),
    (value_error (by linarith) (by norm_num) ht).trans (by norm_num)⟩

end LeanLibrary.ExteriorStep
