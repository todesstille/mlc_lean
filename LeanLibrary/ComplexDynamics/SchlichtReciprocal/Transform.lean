module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Defs

public section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem centered_map {A : ℂ → ℂ} (ha : DifferentiableOn ℂ A (ball 0 (1/2))) (hz : A 0 = 1)
    (hb : ∀ z ∈ ball (0 : ℂ) (1/2), (81/16 : ℂ) - A z ≠ 0 ∧ ‖centered (A z)‖ ≤ 4/9) :
    DifferentiableOn ℂ (centered ∘ A) (ball 0 (1/2)) ∧ (centered ∘ A) 0 = 0 ∧
      MapsTo (centered ∘ A) (ball 0 (1/2)) (closedBall 0 (4/9)) := by
  -- BEGIN PROOF
  refine ⟨(ha.sub_const 1).div (ha.const_sub (81/16)) (fun z hz' ↦ (hb z hz').1), ?_, ?_⟩
  · simp [Function.comp_apply, centered, hz]
  · intro z hz'
    exact mem_closedBall_zero_iff.mpr (hb z hz').2
  -- END PROOF

end LeanLibrary.SchlichtReciprocal
