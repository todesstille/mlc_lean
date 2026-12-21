module

public import LeanLibrary.ComplexDynamics.FullTurnShadow.Model

/-! FullTurnShadow — Compare. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FullTurnShadow

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.SymmetricDrift

variable {L p x : ℕ → ℂ} {c : ℂ}

theorem compare (m : Model D K k L p) (hD : Deep D K) (hc : ‖c‖ ≤ K)
    (hx : 2*K * ‖deviation D k L x c i‖ ≤ D) :
    2*K * ‖x i - L i‖ ≤ D + (depth k i:ℝ) ∧
    ‖x i - L i‖ ≤ 2*K * (D + harm D (arm k i)) := by
  have hk := m.bound
  have hd := hD.unit
  have he := harm_pos hd (depth k i)
  have hh : ‖x i - L i‖ ≤ ‖deviation D k L x c i‖+K * harm D (depth k i) := by
    refine (norm_le_norm_sub_add (x i - L i) (c * primitive D k i)).trans ?_
    unfold deviation primitive
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc he)
  constructor
  · have hb := (mul_le_mul_of_nonneg_right hD.slow he).trans (harm_small hd (depth k i))
    have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*K by linarith)
    nlinarith [mul_nonneg (sq_nonneg K) he]
  have ha := arm_depth k i
  have ht : harm D (depth k i) ≤ harm D (arm k i)+1 := by
    rcases (show depth k i = arm k i ∨ depth k i = arm k i+1 by omega) with ht|ht
    · simp [ht]
    rw [ht,harm_step]
    exact add_le_add le_rfl (inv_le_one_of_one_le₀ (by linarith))
  have hl : ‖deviation D k L x c i‖ ≤ D := by
    nlinarith [norm_nonneg (deviation D k L x c i)]
  refine hh.trans ?_
  nlinarith [harm_pos hd (arm k i),mul_le_mul_of_nonneg_left ht (show 0 ≤ K by linarith)]

theorem far (m : Model D K k L p) (hD : Deep D K) (hc : ‖c‖ ≤ K) (hi : i ≤ k)
    (hx : 2*K * ‖deviation D k L x c i‖ ≤ D) :
    D + (depth k i:ℝ) ≤ 2*K * ‖x i‖ := by
  have hh := (compare m hD hc hx).1
  have hr := norm_sub_norm_le (L i) (x i)
  rw [norm_sub_rev] at hr
  linarith [m.far i hi,mul_le_mul_of_nonneg_left hr (show 0 ≤ K from zero_le_one.trans m.bound)]

end LeanLibrary.FullTurnShadow
