module

public import LeanLibrary.ComplexDynamics.BasinApproximants.Defs

public section

namespace LeanLibrary.BasinApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk

theorem next_high_bound {c z : ℂ} {F G : ℂ → ℂ} (h : HighApprox c F) (hz : z ∈ unitBall)
    (he : G z ^ 2 = scaledRadicand c F z) : ‖G z‖ ≤ 4 := by
  -- BEGIN PROOF
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hm : ‖scaledParameter c * z ^ 2‖ ≤ 2 := by
    rw [norm_mul, norm_pow]
    have hs : ‖z‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg z) hz'.le 2
    exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans (scaled_bound c)
  have he' : ‖G z‖ ^ 2 ≤ 6 := calc
    ‖G z‖ ^ 2 = ‖scaledRadicand c F z‖ := by rw [← norm_pow, he]
    _ ≤ ‖F (radiusStep c z)‖ + ‖scaledParameter c * z^2‖ := norm_sub_le _ _
    _ ≤ 6 := by linarith [h.bounded _ (scaled_disk c hz), hm]
  by_contra! hgt
  have hs := pow_lt_pow_left₀ hgt (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  norm_num at hs
  linarith
  -- END PROOF

end LeanLibrary.BasinApproximants
