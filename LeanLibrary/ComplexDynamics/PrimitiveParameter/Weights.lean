module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem weights_exist {c : ℂ} {p : ℕ} {z : ℕ → ℂ}
    (h : Marking c p z) : ∃ u : ℕ → ℂ, Weights p z u := by
  -- BEGIN PROOF
  let u (i : ℕ) : ℂ := if i = 0 then 1 else ∏ j ∈ Finset.Ico i p, 2 * z j
  refine ⟨u, ⟨by simp [u], by simp [u, h.pos.ne'], ?_⟩⟩
  intro i hi hz
  by_cases hi0 : i = 0
  · subst i
    have hprod := h.alternative.resolve_left hz
    rw [Finset.prod_range_eq_mul_Ico _ h.pos] at hprod
    simpa [u] using hprod.symm
  · simpa only [u, if_neg hi0, if_neg (Nat.succ_ne_zero i)] using
      Finset.prod_eq_prod_Ico_succ_bot hi (fun j => 2 * z j)
  -- END PROOF

end LeanLibrary.PrimitiveParameter
