module

public import LeanLibrary.ComplexDynamics.PetalProjection.Defs

public section

namespace LeanLibrary.PetalProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation

theorem project_fiber {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V) (a y : ℂ) :
    project P y = project P a ↔ ∃ j : ℤ, P.coord y = P.coord a + j := by
  -- BEGIN PROOF
  have hv : criticalValue ≠ 0 := by norm_num [criticalValue]
  have hk : -kappa ≠ 0 := neg_ne_zero.mpr kappa_size.2.2
  constructor
  · intro he
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hv he)
    change -kappa * P.coord y = -kappa * P.coord a + (j : ℂ) * kappa at hj
    refine ⟨-j, mul_left_cancel₀ hk ?_⟩
    rw [Int.cast_neg, hj]
    ring
  · rintro ⟨j, hj⟩
    unfold project
    congr 1
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨-j, ?_⟩
    change -kappa * P.coord y = -kappa * P.coord a + ((-j : ℤ) : ℂ) * kappa
    rw [Int.cast_neg, hj]
    ring
  -- END PROOF

end LeanLibrary.PetalProjection
