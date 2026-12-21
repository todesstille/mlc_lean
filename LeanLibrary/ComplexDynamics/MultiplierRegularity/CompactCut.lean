module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem cut_data {p : ℕ} {z : ℕ → ℂ} {r : ℕ → ℝ} {R t s : ℝ}
    (hr : ∀ i < p, 0 < r i) (ht : 0 < t) (hs : t ≤ s) :
    IsCompact (cut p z r R t) ∧ cut p z r R t ⊆ (poles p z)ᶜ ∧
      cut p z r R s ⊆ cut p z r R t := by
  -- BEGIN PROOF
  have hopen : IsOpen (holes p z r t) :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ : i ∈ Finset.range p => isOpen_ball
  have hclosed : IsClosed (cut p z r R t) := isClosed_closedBall.sdiff hopen
  refine ⟨(isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hclosed (fun _ hw => hw.1), ?_, ?_⟩
  · intro w hw hP
    obtain ⟨i, hi, rfl⟩ := hP
    exact hw.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr
      ⟨hi, mem_ball_self (mul_pos ht (hr i (Finset.mem_range.mp hi)))⟩⟩)
  · intro w hw
    refine ⟨hw.1, fun hhole => hw.2 ?_⟩
    obtain ⟨i, hiBall⟩ := mem_iUnion.mp hhole
    obtain ⟨hi, hball⟩ := mem_iUnion.mp hiBall
    have hle := mul_le_mul_of_nonneg_right hs (hr i (Finset.mem_range.mp hi)).le
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, ball_subset_ball hle hball⟩⟩
  -- END PROOF

end LeanLibrary.MultiplierRegularity
