module

public import LeanLibrary.ComplexDynamics.AbelDistortion.Defs

public section

namespace LeanLibrary.AbelDistortion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem deriv_window {d u : ℂ} (hl : 3/4 ≤ ‖d‖) (hu : ‖d‖ ≤ 5/4)
    (h : 1/36 ≤ ‖d * u‖ ∧ ‖d * u‖ ≤ 4) :
    1/50 ≤ ‖u‖ ∧ ‖u‖ ≤ 6 := by
  -- BEGIN PROOF
  rw [norm_mul] at h
  have hlo := mul_le_mul_of_nonneg_right hl (norm_nonneg u)
  have hhi := mul_le_mul_of_nonneg_right hu (norm_nonneg u)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩
  -- END PROOF

end LeanLibrary.AbelDistortion
