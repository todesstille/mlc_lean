module

public import LeanLibrary.ComplexDynamics.JuliaExpansion.Defs

public section

namespace LeanLibrary.JuliaExpansion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk

theorem forward_estimate {c x w : ℂ} {n : ℕ} {R : ℝ} {H : ℂ → ℂ}
    (h : DiskInverse c x n R H) (hr : 0 < R) (hw : dist w x < R/16)
    (hi : ‖deriv H 0‖ ≤ 4 * dist w x) :
    4 < ‖deriv ((quadraticMap c)^[n]) x‖ := by
  -- BEGIN PROOF
  have he := congrArg norm (inverse_derivative h)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at he
  by_contra hn
  have hb := mul_le_mul_of_nonneg_right (le_of_not_gt hn) (norm_nonneg (deriv H 0))
  linarith
  -- END PROOF

end LeanLibrary.JuliaExpansion
