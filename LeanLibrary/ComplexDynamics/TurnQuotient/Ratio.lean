module

public import LeanLibrary.ComplexDynamics.TurnQuotient.Control

/-! TurnQuotient — Ratio. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TurnQuotient

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.LogarithmicRotation
variable {s z a b : ℂ}

def ratio (s z a : ℂ) := turn s * chord z / chord a

theorem Control.ratio_lower (h : Control B) (hs : ‖s‖ ≤ 2) (hz : ‖z‖ ≤ 3/4)
    (ha : ‖a‖ ≤ 3/4) : 1 ≤ B^3 * ‖ratio s z a‖ := by
  have hn : ratio s z a ≠ 0 := div_ne_zero (mul_ne_zero (turns_nz _)
    (chord_nz (by linarith))) (chord_nz (by linarith))
  have hl : ‖(turn s)⁻¹‖ ≤ B := by rw [← minus_turn]; exact h.rot (by rwa [norm_neg])
  have hb : ‖(ratio s z a)⁻¹‖ ≤ B^3 := by
    rw [ratio,inv_div,div_eq_mul_inv,mul_inv,norm_mul,norm_mul,pow_succ,sq,mul_comm (B*B)]
    exact mul_le_mul (h.upper ha) (mul_le_mul hl (h.lower hz) (norm_nonneg _)
      (zero_le_one.trans h.bound)) (by positivity) (zero_le_one.trans h.bound)
  simpa [← norm_mul,hn] using mul_le_mul_of_nonneg_right hb (norm_nonneg (ratio s z a))

theorem Control.ratio_upper (h : Control B) (hs : ‖s‖ ≤ 2) (hz : ‖z‖ ≤ 3/4)
    (ha : ‖a‖ ≤ 3/4) :
    ‖ratio s z a - 1‖ ≤ (‖s‖+‖z‖+‖a‖)*B^3 := by
  have h₀ : 0 ≤ B := zero_le_one.trans h.bound
  have hn := chord_nz (show ‖a‖ < 1 by linarith)
  have he : ‖turn s * chord z - chord a‖ ≤
      ‖s‖*B*B + (‖z‖*B + ‖a‖*B) := by
    rw [show turn s * chord z - chord a =
      (turn s-1)*chord z + ((chord z-chord 0)-(chord a-chord 0)) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sub_le_of_le (h.vary hz) (h.vary ha)))
    rw [norm_mul]
    exact mul_le_mul (h.small hs) (h.upper hz) (norm_nonneg _) (by positivity)
  rw [ratio,div_sub_one hn,div_eq_mul_inv,norm_mul]
  refine (mul_le_mul he (h.lower ha) (norm_nonneg _) (by positivity)).trans ?_
  have hi := mul_le_mul_of_nonneg_left h.bound (show 0 ≤ (‖z‖+‖a‖)*B^2 by positivity)
  linarith

end LeanLibrary.TurnQuotient
