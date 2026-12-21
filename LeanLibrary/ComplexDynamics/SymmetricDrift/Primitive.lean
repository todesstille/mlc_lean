module

public import LeanLibrary.ComplexDynamics.SymmetricDrift.Pole

/-! SymmetricDrift — Primitive. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SymmetricDrift

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

def arm (k i : ℕ) := min i (k-1-i)

def side (k i : ℕ) : ℂ := if i ≤ k-1-i then 1 else -1

def primitive (D : ℝ) (k i : ℕ) : ℂ := harm D (depth k i)

@[simp] theorem side_norm (k i : ℕ) : ‖side k i‖ = 1 := by unfold side;split <;> simp

theorem arm_depth (k i : ℕ) : arm k i ≤ depth k i ∧ depth k i ≤ arm k i+1 := by
  unfold arm depth;omega

theorem arm_charge (hD : 1 ≤ D) (k i : ℕ) :
    rem D (arm k i) + (k:ℝ)⁻¹ ≤ charge D k i := by
  unfold arm charge
  rcases le_total i (k-1-i) with h|h
  · rw [min_eq_left h];linarith [rem_pos hD (k-1-i)]
  rw [min_eq_right h];linarith [rem_pos hD i]

theorem primitive_step (hD : 1 ≤ D) (hi : i < k) :
    ‖1 / (side k i * ((D+(arm k i:ℝ) : ℝ) : ℂ)) -
      (primitive D k (i+1)-primitive D k i)‖ ≤ 2*(k:ℝ)⁻¹ := by
  unfold primitive side arm
  rcases step_cases hi with ⟨hl,hr⟩|⟨hl,hr⟩|⟨hl,hr,hk⟩
  · have hh : i ≤ k-1-i := by unfold depth at *;omega
    simp [hl,hr,hh,harm_step,one_div]
  · have hh : k-1-i < i := by unfold depth at *;omega
    simp [hl,hr,not_le.mpr hh,min_eq_right hh.le,harm_step,one_div]
    rw [← neg_add_rev,inv_neg,neg_add_cancel,norm_zero]; positivity
  have hh : i ≤ k-1-i := by omega
  rw [hl,hr,ite_eq_left_of_eq_true _ _ (eq_true hh),min_eq_left hh,sub_self,sub_zero,one_mul,one_div,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  have : 0 < k := by omega
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by linarith) (by positivity),hk]
  push_cast;linarith

end LeanLibrary.SymmetricDrift
