module

public import LeanLibrary.ComplexDynamics.CriticalPetal.Defs

public section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

theorem height_radius {y : ℂ} {t : ℝ} (ht : 0 < t) (hy : t ≤ (y⁻¹).re) :
    y ≠ 0 ∧ ‖y‖ ≤ 1/t := by
  -- BEGIN PROOF
  have hne : y ≠ 0 := by
    intro h
    subst y
    simp only [inv_zero, zero_re] at hy
    exact ht.not_ge hy
  have hbound := hy.trans (Complex.re_le_norm y⁻¹)
  rw [norm_inv, ← one_div] at hbound
  have hmul := (le_div_iff₀ (norm_pos_iff.mpr hne)).mp hbound
  exact ⟨hne, (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hmul)⟩
  -- END PROOF

end LeanLibrary.CriticalPetal
