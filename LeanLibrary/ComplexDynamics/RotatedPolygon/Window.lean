module

public import LeanLibrary.ComplexDynamics.RotatedPolygon.Affine

/-! RotatedPolygon — Window. -/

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

structure Window (D B : ℝ) (k : ℕ) (a s : ℂ) : Prop where
  rot : Resonance k a s
  ctrl : Control B
  deep : 1 ≤ D
  shift : ‖s+2*D‖ ≤ D/4
  length : 1000*B^6*D ≤ k

theorem Window.shift_norm (h : Window D B k a s) : ‖s‖ ≤ 3*D := by
  have hh := norm_le_norm_sub_add s (-2*(D:ℂ))
  rw [neg_mul,sub_neg_eq_add,norm_neg,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by linarith [h.deep]),Complex.norm_ofNat] at hh
  linarith [h.shift,h.deep]

theorem Window.small (h : Window D B k a s) : D*‖a‖ ≤ 1/100 := by
  have hd : 0 < D := by linarith [h.deep]
  have hl := one_le_pow₀ h.ctrl.bound (n := 6)
  have he : 1000*D ≤ k := by nlinarith [h.length]
  linarith [mul_le_mul_of_nonneg_right he (norm_nonneg a),h.rot.speed]

theorem Window.displ (h : Window D B k a s) :
    ‖affine D a k - (D+s)‖ ≤ 24*B^3 * D^2 * (k:ℝ)⁻¹ := by
  have hb : 1 ≤ B := h.ctrl.bound
  have hd : 1 ≤ D := h.deep
  have ht := h.shift_norm
  have hj : ‖s*a‖ ≤ 3*D*‖a‖ := by rw [norm_mul];gcongr
  have hh := h.ctrl.ratio_upper (by simp : ‖(0:ℂ)‖ ≤ 2)
    (show ‖s*a‖ ≤ 3/4 by linarith [h.small]) (show ‖-a‖ ≤ 3/4 by rw [norm_neg];exact h.rot.small)
  rw [norm_zero,norm_neg,zero_add] at hh
  rw [affine_end D h.rot,add_sub_add_left_eq_sub,← mul_sub_one,norm_mul]
  have : 0 ≤ B := by linarith
  calc
    _ ≤ 3*D * ((3*D*‖a‖ + D*‖a‖)*B^3) := by
      refine mul_le_mul ht (hh.trans ?_) (norm_nonneg _) (by linarith)
      gcongr;exact le_mul_of_one_le_left (norm_nonneg _) hd
    _ = 12*B^3*D^2*‖a‖ := by ring
    _ ≤ 12*B^3*D^2*(2*(k:ℝ)⁻¹) := by gcongr;exact h.rot.rate
    _ = _ := by ring

end LeanLibrary.RotatedPolygon
