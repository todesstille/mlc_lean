module

public import LeanLibrary.ComplexDynamics.RotatedPolygon.Radius

/-! RotatedPolygon — Result. -/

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

theorem Window.model (h : Window D B k a s) (hK : 40*B^3 ≤ K) :
    Model D K k (affine D a) (phase a) := by
  have hd := h.deep
  have hb := h.ctrl.bound
  have hb₀ : 0 ≤ B := by linarith
  have hd₀ : 0 < D := by linarith
  have hh := one_le_pow₀ (n := 3) hb
  have hb' : B ≤ B^3 := by nlinarith [mul_nonneg hb₀ (sq_nonneg (B-1))]
  have ha (i : ℕ) : D+(depth k i:ℝ) ≤ 2*(D+(arm k i:ℝ)) := by
    have hl := (arm_depth k i).2
    have ht : (depth k i:ℝ) ≤ (arm k i:ℝ)+1 := by exact_mod_cast hl
    linarith
  refine ⟨by linarith,fun i hi => (h.far hi).trans (mul_le_mul_of_nonneg_right
    (by linarith) (norm_nonneg _)),?_,?_⟩
  · intro i hi
    obtain ⟨T,o,b,u⟩ := h.edge hi.le
    refine (u.square_phase h).trans ?_
    have he := mul_le_mul_of_nonneg_left (ha i) hb₀
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right (show 32*B ≤ K by linarith) (show 0 ≤ D+(arm k i:ℝ) by positivity)]) (by positivity)
  intro i hi
  obtain ⟨T,o,b,u⟩ := h.edge hi.le
  rw [u.sign hi]
  have hr := (u.traces h).2
  have ht : ‖(T + o * (depth k i:ℂ)) - o * ((D+(arm k i:ℝ):ℝ):ℂ)‖ ≤ 2*D := by
    have hl : (depth k i:ℝ) - arm k i ∈ Icc (0:ℝ) 1 := by
      obtain ⟨hl,hr⟩ := arm_depth k i
      exact ⟨sub_nonneg.mpr (by exact_mod_cast hl),sub_le_iff_le_add'.mpr (by exact_mod_cast hr)⟩
    rw [show (T + o * (depth k i:ℂ)) - o * ((D+(arm k i:ℝ):ℝ):ℂ) =
      (T - o*D) + o * (((depth k i:ℝ)-arm k i : ℝ):ℂ) by push_cast;ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,u.orient,one_mul,Complex.norm_real,Real.norm_of_nonneg hl.1]
    linarith [u.center,hl.2]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (T+o*(depth k i:ℂ)) _).trans
    ((add_le_add hr ht).trans ?_)
  rw [mul_add K,add_comm]
  refine add_le_add (by nlinarith) ?_
  calc
    _ ≤ 8*B^3*(2*(D+(arm k i:ℝ)))^2*(k:ℝ)⁻¹ := by gcongr;exact ha i
    _ = 32*B^3*((D+(arm k i:ℝ))^2*(k:ℝ)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end LeanLibrary.RotatedPolygon
