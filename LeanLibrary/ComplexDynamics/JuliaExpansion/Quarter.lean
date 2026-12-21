module

public import LeanLibrary.ComplexDynamics.JuliaExpansion.Defs

public section

namespace LeanLibrary.JuliaExpansion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk

theorem inverse_omission {c x w : ℂ} {n : ℕ} {R : ℝ} {H : ℂ → ℂ}
    (h : DiskInverse c x n R H) (hr : 0 < R) (hw : w ∉ H '' unitBall) :
    ‖deriv H 0‖ ≤ 4 * dist w x := by
  -- BEGIN PROOF
  have hi := inverse_inj h hr
  have hd := disk_slope h.analytic hi
  have hq := Complex.one_fourth_le_norm_of_notMem_image_of_isSchlicht
    (normalize_univalent h.analytic hi hd) (omitted_normalized hd hw)
  rw [norm_div, h.value] at hq
  have hh := (le_div_iff₀ (norm_pos_iff.mpr hd)).mp hq
  rw [dist_eq_norm]
  linarith
  -- END PROOF

end LeanLibrary.JuliaExpansion
