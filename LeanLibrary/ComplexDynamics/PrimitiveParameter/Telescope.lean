module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem weight_sum {c : ℂ} {p : ℕ} {z u v : ℕ → ℂ}
    (h : Marking c p z) (hu : Weights p z u) (hv : v 0 = 0)
    (hs : ∀ i : ℕ, v (i+1) = 2 * z i * v i + 1) :
    ∑ i ∈ Finset.range p, u (i+1) = v p := by
  -- BEGIN PROOF
  calc
    (∑ i ∈ Finset.range p, u (i+1)) =
        ∑ i ∈ Finset.range p, (v (i+1) * u (i+1) - v i * u i) := by
      refine Finset.sum_congr rfl (fun i hi ↦ ?_)
      have hip := Finset.mem_range.mp hi
      by_cases hz : z i = 0
      · have hi0 : i = 0 := by
          by_contra hne
          exact (h.regular i hip hne) hz
        have hvi : v i = 0 := by simpa only [hi0] using hv
        simp only [hs i, hvi, mul_zero, zero_add, one_mul, zero_mul, sub_zero]
      · rw [hs i, hu.step i hip hz]
        ring
    _ = v p := by
      rw [Finset.sum_range_sub (fun i ↦ v i * u i) p, hu.terminal, hv, mul_one, zero_mul, sub_zero]
  -- END PROOF

end LeanLibrary.PrimitiveParameter
