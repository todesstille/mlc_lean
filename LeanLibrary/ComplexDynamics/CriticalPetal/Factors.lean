module

public import LeanLibrary.ComplexDynamics.CriticalPetal.Defs

public section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

theorem factor_control {z : ℂ} (hz : ‖z‖ ≤ 1/10) :
    19/20 ≤ ‖1-z/2‖ ∧ 1-z/2 ≠ 0 ∧ 1+z/2 ≠ 0 := by
  -- BEGIN PROOF
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hhalf : ‖z / 2‖ ≤ 1 / 20 := by rw [norm_div, htwo]; linarith
  have hminus := norm_sub_norm_le (1 : ℂ) (z / 2)
  have hplus := norm_sub_norm_le (1 : ℂ) (-(z / 2))
  rw [norm_one] at hminus
  rw [norm_one, norm_neg, sub_neg_eq_add] at hplus
  refine ⟨by linarith, norm_pos_iff.mp ?_, norm_pos_iff.mp ?_⟩ <;> linarith
  -- END PROOF

end LeanLibrary.CriticalPetal
