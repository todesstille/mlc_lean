module

public import LeanLibrary.ComplexDynamics.SymmetricDrift.Harmonic

/-! SymmetricDrift — Charge. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SymmetricDrift

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

theorem charge_pos (hD : 1 ≤ D) (k i : ℕ) : 0 ≤ charge D k i :=
  add_nonneg (add_nonneg (by positivity) (rem_pos hD _)) (rem_pos hD _)

theorem charge_total (hD : 1 ≤ D) (k : ℕ) :
    ∑ i ∈ Finset.range k, charge D k i ≤ 9 := by
  unfold charge
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_range_reflect,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have ht := rem_total hD k
  have hh : (k:ℝ) * (k:ℝ)⁻¹ ≤ 1 := by
    by_cases h : k = 0
    · simp [h]
    rw [mul_inv_cancel₀ (by exact_mod_cast h)]
  linarith

theorem charge_partial (hD : 1 ≤ D) (hi : i ≤ k) :
    ∑ j ∈ Finset.range i, charge D k j ≤ 9 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
    (fun j _ _ => charge_pos hD _ j)).trans (charge_total hD _)

def depth (k i : ℕ) := min i (k-i)

theorem step_cases (hi : i < k) :
    (depth k i = i ∧ depth k (i+1) = i+1) ∨
    (depth k i = k-1-i+1 ∧ depth k (i+1) = k-1-i) ∨
    (depth k i = i ∧ depth k (i+1) = i ∧ k = 2*i+1) := by
  unfold depth
  omega

end LeanLibrary.SymmetricDrift
