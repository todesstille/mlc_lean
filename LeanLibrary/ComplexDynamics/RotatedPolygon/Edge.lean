module

public import LeanLibrary.ComplexDynamics.RotatedPolygon.Window

/-! RotatedPolygon — Edge. -/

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

theorem Window.finish (h : Window D B k a s) : ‖affine D a k + D‖ ≤ D/2 := by
  have hb := h.ctrl.bound
  have hd : 0 < D := by linarith [h.deep]
  have hk : 0 < k := h.rot.pos
  have h₁ : 24*B^3 * D^2 * (k:ℝ)⁻¹ ≤ D/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have hh := one_le_pow₀ (n := 3) hb
    have hg := mul_le_mul_of_nonneg_right h.length hd.le
    have hq : 0 ≤ (B^6 - B^3)*D^2 :=
      mul_nonneg (by nlinarith [sq_nonneg (B^3-1)]) (sq_nonneg _)
    linarith [show 0 ≤ B^3*D^2 by have : 0 ≤ B := zero_le_one.trans hb;positivity]
  rw [show affine D a k + D = (affine D a k-(D+s)) + (s+2*D) by ring]
  exact (norm_add_le _ _).trans (by linarith [h.shift,h.displ])

/-- Read the same polygon from the nearer endpoint. -/
structure Edge (D : ℝ) (k i : ℕ) (a T o b : ℂ) : Prop where
  orient : ‖o‖ = 1
  offset : ‖b‖ ≤ 3*D
  center : ‖T-o*D‖ ≤ D/2
  point : affine D a i = T + o * (depth k i:ℂ) * ratio (b*a) (o*(depth k i:ℂ)*a) (-a)
  power : turn a^i = turn (b*a + o * (depth k i:ℂ)*a)
  sign : i < k → side k i = o

theorem Window.edge (h : Window D B k a s) (hi : i ≤ k) :
    ∃ T o b, Edge D k i a T o b := by
  have hd := h.deep
  by_cases he : i < k-i
  · have hh : depth k i = i := min_eq_left he.le
    refine ⟨D,1,0,by simp,by simp;linarith,by simp;linarith,?_,?_,?_⟩
    · simp only [hh,one_mul,zero_mul,ratio,turn_jet.2.1,affine,← powers,← chord_identity,
        (denominator h.rot).1]
      have := h.rot.ne
      have := chord_nz (show ‖-a‖ < 1 by rw [norm_neg];linarith [h.rot.small])
      field_simp
    · simp [hh,powers]
    intro hi
    unfold side
    simp [show i ≤ k-1-i by omega]
  have hh : depth k i = k-i := min_eq_right (by omega)
  refine ⟨affine D a k,-1,s,by simp,h.shift_norm,by simpa using h.finish,?_,?_,?_⟩
  · rw [hh,affine_back D h.rot (show i+(k-i) = k by omega)]
    simp [sub_eq_add_neg]
  · rw [hh,neg_one_mul,← powers,add_turn,← h.rot.period,← powers,← add_turn,Nat.cast_sub hi]
    congr 1;ring
  intro hi
  simp [side,show ¬i ≤ k-1-i by omega]

end LeanLibrary.RotatedPolygon
