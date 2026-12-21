module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Defs

public section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem ratio_holomorphic {f : ℂ → ℂ} (hf : IsSchlicht f)
    (hn : ∀ z ∈ ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    DifferentiableOn ℂ (ratio f) (ball 0 1) ∧ ratio f 0 = 1 := by
  -- BEGIN PROOF
  have hd := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr
    hf.differentiableOn
  exact ⟨hd.inv hn, by rw [ratio, dslope_same, hf.deriv_zero, inv_one]⟩
  -- END PROOF

end LeanLibrary.SchlichtReciprocal
