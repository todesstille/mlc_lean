module

public import LeanLibrary.ComplexDynamics.DiskRadical.Defs

public section

namespace LeanLibrary.DiskRadical

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem choose_sign {w : ℂ} (h : realStart (w^2)) : realStart w ∨ realStart (-w) := by
  -- BEGIN PROOF
  have him : (w ^ 2).im = 0 := h.1
  have hre : 1 ≤ (w ^ 2).re := h.2
  rw [pow_two, mul_im] at him
  rw [pow_two, mul_re] at hre
  have hn : w.re ≠ 0 := by
    intro hz
    rw [hz] at hre
    nlinarith [sq_nonneg w.im]
  have hm : w.re * w.im = 0 := by nlinarith
  have hi := (mul_eq_zero.mp hm).resolve_left hn
  by_cases hp : 0 ≤ w.re
  · left
    refine ⟨hi, le_of_not_gt fun hlt => ?_⟩
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hlt.le), sq_nonneg w.im]
  · right
    refine ⟨by simp [hi], ?_⟩
    rw [neg_re]
    apply le_of_not_gt
    intro hlt
    have hneg : 0 ≤ -w.re := by linarith
    nlinarith [mul_nonneg hneg (sub_nonneg.mpr hlt.le), sq_nonneg w.im]
  -- END PROOF

end LeanLibrary.DiskRadical
