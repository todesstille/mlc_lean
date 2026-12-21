module

public import LeanLibrary.ComplexDynamics.AbelDistortion.Defs

public section

namespace LeanLibrary.AbelDistortion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem step_norm {d : ℂ} (hd : ‖d-1‖ ≤ 1/4) : 3/4 ≤ ‖d‖ ∧ ‖d‖ ≤ 5/4 ∧ d ≠ 0 := by
  -- BEGIN PROOF
  have hh := norm_sub_norm_le d (1 : ℂ)
  have hl := norm_sub_norm_le (1 : ℂ) d
  rw [norm_one] at hh
  rw [norm_one, norm_sub_rev] at hl
  have hlow : (3 : ℝ) / 4 ≤ ‖d‖ := by linarith
  exact ⟨hlow, by linarith, norm_pos_iff.mp (by linarith)⟩
  -- END PROOF

end LeanLibrary.AbelDistortion
