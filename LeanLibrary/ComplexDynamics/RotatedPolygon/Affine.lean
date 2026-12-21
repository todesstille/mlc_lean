module

public import LeanLibrary.ComplexDynamics.TurnQuotient.Result

/-! Affine comparison for a complete signed rotation. -/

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

def affine (D : ℝ) (a : ℂ) (i : ℕ) :=
  (D:ℂ) + (turn a ^ i - 1) / (1 - turn (-a))

def phase (a : ℂ) (i : ℕ) := (turn a ^ (i+1))^2

@[simp] theorem affine_zero (D : ℝ) (a : ℂ) : affine D a 0 = D := by simp [affine]

theorem denominator (h : Resonance k a s) :
    1 - turn (-a) = a * chord (-a) ∧ 1 - turn (-a) ≠ 0 := by
  have he := chord_identity (-a)
  rw [neg_mul] at he
  have hd : 1 - turn (-a) = a * chord (-a) := by linear_combination he
  refine ⟨hd,?_⟩
  rw [hd]
  exact mul_ne_zero h.ne (chord_nz (by rw [norm_neg];linarith [h.small]))

theorem increment (D : ℝ) (h : Resonance k a s) (i : ℕ) :
    affine D a (i+1) - affine D a i = turn a ^ (i+1) := by
  simp only [affine,add_sub_add_left_eq_sub,← sub_div,sub_sub_sub_cancel_right]
  rw [div_eq_iff (denominator h).2,minus_turn,pow_succ]
  have := turns_nz a
  field_simp

theorem affine_end (D : ℝ) (h : Resonance k a s) :
    affine D a k = D + s * ratio 0 (s*a) (-a) := by
  rw [affine,h.period,(denominator h).1,← chord_identity,ratio,turn_jet.2.1,one_mul]
  have := h.ne
  have := chord_nz (show ‖-a‖ < 1 by rw [norm_neg];linarith [h.small])
  field_simp

theorem affine_back (D : ℝ) (h : Resonance k a s) (hij : i+j = k) :
    affine D a i = affine D a k - j * ratio (s*a) (-(j:ℂ)*a) (-a) := by
  have he : turn a^i = turn (s*a) * turn (-(j:ℂ)*a) := by
    rw [← h.period,← hij,← powers,← powers,← add_turn,Nat.cast_add]
    congr 1;ring
  rw [affine,affine,h.period,he,(denominator h).1,ratio]
  have hh := chord_identity (-(j:ℂ)*a)
  rw [show turn (-(j:ℂ)*a) = -(j:ℂ)*a*chord (-(j:ℂ)*a)+1 by rw [hh];ring]
  have := h.ne
  have := chord_nz (show ‖-a‖ < 1 by rw [norm_neg];linarith [h.small])
  field_simp
  ring

end LeanLibrary.RotatedPolygon
