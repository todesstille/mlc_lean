module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem adjoint_exists {c : ℂ} {p : ℕ} {z d : ℕ → ℂ}
    (h : Cycle c p z d) (hne : d p ≠ 1) :
    ∃ u : ℕ → ℂ, Adj p z u := by
  -- BEGIN PROOF
  let S : ℕ → ℂ := fun n => ∑ i ∈ Finset.range n, d i / z i
  let b := S p / (1 - d p)
  have hb : b * (1 - d p) = S p := div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)
  refine ⟨fun n => (b - S n) / d n, ⟨?_, ?_⟩⟩
  · have hzero : S 0 = 0 := Finset.sum_range_zero _
    have hclose : b - S p = b * d p := by rw [← hb]; ring
    change (b - S p) / d p = (b - S 0) / d 0
    rw [hclose, hzero, h.start, sub_zero, div_one, mul_div_cancel_right₀ _ (h.regular p le_rfl)]
  · intro i hi
    have hsum : S (i + 1) = S i + d i / z i := Finset.sum_range_succ _ _
    change (b - S (i + 1)) / d (i + 1) =
      (b - S i) / d i / (2 * z i) - 1 / (2 * (z i) ^ 2)
    rw [hsum, h.chain i hi]
    field_simp [h.nonzero i hi, h.regular i hi.le]
    ring
  -- END PROOF

end LeanLibrary.MultiplierRegularity
