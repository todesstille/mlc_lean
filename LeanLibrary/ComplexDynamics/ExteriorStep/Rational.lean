module

public import LeanLibrary.ComplexDynamics.ExteriorChart.Result

/-! Rational identities for the outer model and its derivative. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorStep

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

/-- The nonconstant part of the derivative in the variable v = 1/u. -/
def D (v : ℂ) := 49 + 75*v + 90*v^2 + 38*v^3 + 5*v^4 - v^5

/-- After taking out the pole 49/(u-13/4), the quadratic term has
coefficient 3/4 rather than 160. -/
def E (v : ℂ) := 3/4 - 123*v + 16.5*v^2 - 35*v^3 - 3.25*v^4

theorem Q_deriv_formula (hu : 1 < ‖u‖) :
    deriv Q u = (u+1)^5 * (u^2-10*u+1) / (u^2 * (u-1)^5) := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans hu)
  have he := sub_ne_zero.mpr (ne_of_apply_ne norm (show ‖u‖ ≠ ‖(1:ℂ)‖ by rw [norm_one]; linarith))
  have hd := (((hasDerivAt_id' u).add_const 1).pow 6).div
    ((hasDerivAt_id' u).mul (((hasDerivAt_id' u).sub_const 1).pow 4))
    (mul_ne_zero hn (pow_ne_zero 4 he))
  unfold Q
  erw [hd.deriv]
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

theorem D_eval (hu : 1 < ‖u‖) :
    1 - deriv Q u = u⁻¹^2 * D u⁻¹ / (1 - u⁻¹)^5 := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans hu)
  have he := sub_ne_zero.mpr (ne_of_apply_ne norm (show ‖u‖ ≠ ‖(1:ℂ)‖ by rw [norm_one]; linarith))
  rw [Q_deriv_formula hu, D, show 1 - u⁻¹ = (u-1)/u by field_simp]
  field_simp
  ring

theorem E_eval (hu : 3.25 < ‖u‖) :
    Q u - u - 10 - 49 / (u - 3.25) =
    u⁻¹^2 * E u⁻¹ / ((1 - u⁻¹)^4 * (1 - 3.25 * u⁻¹)) := by
  have hn := norm_pos_iff.mp (by linarith : 0 < ‖u‖)
  have he := sub_ne_zero.mpr (ne_of_apply_ne norm (show ‖u‖ ≠ ‖(1:ℂ)‖ by rw [norm_one]; linarith))
  have hp := sub_ne_zero.mpr (ne_of_apply_ne norm
    (show ‖u‖ ≠ ‖(3.25:ℂ)‖ by norm_num; linarith))
  rw [Q, E, show 1 - u⁻¹ = (u-1)/u by field_simp,
    show 1 - 3.25 * u⁻¹ = (u-3.25)/u by field_simp]
  field_simp
  ring

end LeanLibrary.ExteriorStep
