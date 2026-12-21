module

public import LeanLibrary.ComplexDynamics.AbelDistortion.Defs

public section

namespace LeanLibrary.AbelDistortion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem scaled_step {R : ℝ} {d : ℂ} (hr : 3/2 ≤ R) (hd : ‖d‖ ≤ 5/4) :
    ‖d / (R:ℂ)‖ ≤ 5/6 ∧ (13 ≤ R → ‖d / (R:ℂ)‖ ≤ 1/10) := by
  -- BEGIN PROOF
  have hp : 0 < R := by linarith
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  exact ⟨(div_le_iff₀ hp).mpr (by linarith),
    fun h => (div_le_iff₀ hp).mpr (by linarith)⟩
  -- END PROOF

end LeanLibrary.AbelDistortion
