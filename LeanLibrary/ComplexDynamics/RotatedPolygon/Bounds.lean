module

public import LeanLibrary.ComplexDynamics.RotatedPolygon.Edge

/-! RotatedPolygon — Bounds. -/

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

theorem Window.span (h : Window D B k a s) (i : ℕ) :
    (depth k i:ℝ) * ‖a‖ ≤ 3/4 := by
  have hh : 2*(depth k i:ℝ) ≤ k := by
    exact_mod_cast (show 2*depth k i ≤ k by unfold depth;omega)
  linarith [mul_le_mul_of_nonneg_right hh (norm_nonneg a),h.rot.speed]

theorem Edge.traces (u : Edge D k i a T o b) (h : Window D B k a s) :
    (depth k i:ℝ) ≤ B^3*‖affine D a i - T‖ ∧
    ‖affine D a i - (T+o*(depth k i:ℂ))‖ ≤ 8*B^3*(D+(depth k i:ℝ))^2*(k:ℝ)⁻¹ := by
  have hb : 0 ≤ B := zero_le_one.trans h.ctrl.bound
  have hd := h.deep
  have ha : ‖b*a‖ ≤ 3*D * ‖a‖ := by rw [norm_mul];gcongr;exact u.offset
  have hs : ‖b*a‖ ≤ 2 := by linarith [h.small]
  have he : ‖o*(depth k i:ℂ)*a‖ = (depth k i:ℝ)*‖a‖ := by
    rw [norm_mul,norm_mul,u.orient,one_mul,Complex.norm_natCast]
  have hz : ‖o*(depth k i:ℂ)*a‖ ≤ 3/4 := he.trans_le (h.span i)
  have hg : ‖-a‖ ≤ 3/4 := by rw [norm_neg];exact h.rot.small
  constructor
  · rw [u.point,add_sub_cancel_left,norm_mul,norm_mul,u.orient,one_mul,Complex.norm_natCast]
    have hh := mul_le_mul_of_nonneg_left (h.ctrl.ratio_lower hs hz hg)
      (Nat.cast_nonneg (α := ℝ) (depth k i))
    linarith
  rw [u.point,add_sub_add_left_eq_sub,← mul_sub_one,norm_mul,norm_mul,u.orient,
    one_mul,Complex.norm_natCast]
  have hh := h.ctrl.ratio_upper hs hz hg
  rw [he,norm_neg] at hh
  have hl : ‖b*a‖ + (depth k i:ℝ)*‖a‖ + ‖a‖ ≤ 4*(D+(depth k i:ℝ))*‖a‖ := by
    nlinarith [norm_nonneg a,show 0 ≤ (depth k i:ℝ)*‖a‖ by positivity]
  have hl' : 0 < D := by linarith
  calc
    _ ≤ (D+(depth k i:ℝ)) * (4*(D+(depth k i:ℝ))* (2*(k:ℝ)⁻¹) * B^3) := by
      refine mul_le_mul (by linarith) (hh.trans ?_) (norm_nonneg _) (by positivity)
      gcongr;exact hl.trans (mul_le_mul_of_nonneg_left h.rot.rate (by positivity))
    _ = _ := by ring

theorem Edge.square_phase (u : Edge D k i a T o b) (h : Window D B k a s) :
    ‖phase a i - 1‖ ≤ 16*B*(D+(depth k i:ℝ))*(k:ℝ)⁻¹ := by
  let v := b*a + o*(depth k i:ℂ)*a+a
  have hh : ‖v‖ ≤ 3*D*‖a‖ + (depth k i:ℝ)*‖a‖ + ‖a‖ := by
    refine (norm_add_le _ _).trans (add_le_add ( (norm_add_le _ _).trans ?_) le_rfl)
    rw [norm_mul b,norm_mul,norm_mul,u.orient,one_mul,Complex.norm_natCast]
    gcongr; exact u.offset
  have hd := h.deep
  have hz : ‖v+v‖ ≤ 2 := by
    nlinarith [norm_add_le v v,h.small,h.span i,norm_nonneg a]
  have hr : ‖v+v‖ ≤ 8*(D+(depth k i:ℝ))*‖a‖ := by
    nlinarith [norm_add_le v v,norm_nonneg a,show 0 ≤ (depth k i:ℝ)*‖a‖ by positivity]
  have he : phase a i = turn (v+v) := by rw [phase,pow_succ (turn a),u.power,sq,add_turn v];unfold v; rw [add_turn _ a]
  rw [he]
  have hb := zero_le_one.trans h.ctrl.bound
  calc
    _ ≤ 8*(D+(depth k i:ℝ))*(2*(k:ℝ)⁻¹)*B := by
      refine (h.ctrl.small hz).trans (mul_le_mul_of_nonneg_right (hr.trans ?_) hb)
      exact mul_le_mul_of_nonneg_left h.rot.rate (by have : 0 < D := zero_lt_one.trans_le hd;positivity)
    _ = _ := by ring

end LeanLibrary.RotatedPolygon
