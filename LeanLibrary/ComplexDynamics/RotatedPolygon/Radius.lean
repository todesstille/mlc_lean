module

public import LeanLibrary.ComplexDynamics.RotatedPolygon.Bounds

/-! RotatedPolygon — Radius. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotatedPolygon

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.LogarithmicRotation
variable {s z a b : ℂ}

open LeanLibrary.TurnQuotient

open LeanLibrary.SymmetricDrift LeanLibrary.FullTurnShadow
variable {e o b T : ℂ}

theorem radius_test {t y : ℝ} (hd : 1 ≤ D) (hb : 1 ≤ B) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (hk : 0 < k) (hl : 1000*B^6*D ≤ k)
    (h₁ : t ≤ 3*B^3*D+B^3*y) (h₂ : t/2 ≤ y+8*B^3*t^2*(k:ℝ)⁻¹) :
    t ≤ 6*B^3*y := by
  have hh := one_le_pow₀ (n := 3) hb
  by_cases h : 6*B^3*D ≤ t
  · have := mul_nonneg (show 0 ≤ B^3 by linarith) hy
    linarith
  have h₃ : 8*B^3*t^2*(k:ℝ)⁻¹ ≤ t/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_left (le_of_not_ge h)
      (show 0 ≤ B^3*t by have : 0 ≤ B := zero_le_one.trans hb;positivity)
    have h₄ := mul_le_mul_of_nonneg_right hl ht
    have hh := mul_nonneg (sq_nonneg (B^3)) (mul_nonneg (show 0 ≤ D by linarith) ht)
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hh hy]

theorem Window.far (h : Window D B k a s) (hi : i ≤ k) :
    D+(depth k i:ℝ) ≤ 6*B^3*‖affine D a i‖ := by
  obtain ⟨T,o,b,u⟩ := h.edge hi
  obtain ⟨hl,hr⟩ := u.traces h
  have hd := h.deep
  have hb := h.ctrl.bound
  have hh := one_le_pow₀ (n := 3) hb
  have hn := norm_le_norm_sub_add T (o*D)
  rw [norm_mul,u.orient,one_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)] at hn
  refine radius_test hd hb (norm_nonneg _) (by linarith) h.rot.pos h.length ?_ ?_
  · have he : ‖affine D a i - T‖ ≤ ‖affine D a i‖ + 2*D :=
      (norm_sub_le _ _).trans (by linarith [u.center])
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ B^3 by linarith)]
  have he := norm_sub_norm_le (o*((D+(depth k i:ℝ):ℝ):ℂ)) (T+o*(depth k i:ℂ))
  rw [norm_mul,u.orient,one_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith),
    Complex.ofReal_add,Complex.ofReal_natCast,mul_add,add_sub_add_right_eq_sub,norm_sub_rev] at he
  have hf := norm_sub_norm_le (T+o*(depth k i:ℂ)) (affine D a i)
  rw [norm_sub_rev] at hf
  linarith [u.center]

end LeanLibrary.RotatedPolygon
