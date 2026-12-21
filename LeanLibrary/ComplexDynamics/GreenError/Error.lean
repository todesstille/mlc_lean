module

public import LeanLibrary.ComplexDynamics.GreenError.Defs

public section

namespace LeanLibrary.GreenError

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight

theorem scale_error {c z : ℂ} {n : ℕ}
    (he : |potential c ((quadraticMap c)^[n] z) - logSize ((quadraticMap c)^[n] z)| ≤ logCost c) :
    |potential c z - heightApprox n c z| ≤ ((2:ℝ)⁻¹)^n * logCost c := by
  -- BEGIN PROOF
  have hpos : 0 ≤ ((2 : ℝ)⁻¹)^n := by positivity
  have hcancel : ((2 : ℝ)⁻¹)^n * 2^n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  calc
    |potential c z - heightApprox n c z| =
        |((2 : ℝ)⁻¹)^n *
          (potential c ((quadraticMap c)^[n] z) - logSize ((quadraticMap c)^[n] z))| := by
      rw [mul_sub, quadratic_height, ← mul_assoc, hcancel, one_mul, heightApprox]
    _ ≤ ((2 : ℝ)⁻¹)^n * logCost c := by
      rw [abs_mul, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left he hpos
  -- END PROOF

end LeanLibrary.GreenError
