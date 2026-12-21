module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Defs

public section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem slope_nonzero {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    dslope f 0 z ≠ 0 := by
  -- BEGIN PROOF
  by_cases he : z = 0
  · rw [he, dslope_same, hf.deriv_zero]
    exact one_ne_zero
  · intro hzero
    have hdiff := sub_smul_dslope f 0 z
    rw [hzero, smul_zero] at hdiff
    have hval : f z = f 0 := sub_eq_zero.mp hdiff.symm
    exact he (hf.injOn hz (mem_ball_self zero_lt_one) hval)
  -- END PROOF

end LeanLibrary.SchlichtReciprocal
