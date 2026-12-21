module

public import LeanLibrary.ComplexDynamics.HighPotential.Defs

public section

namespace LeanLibrary.HighPotential

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration

theorem seed_pole {c z : ℂ} {g : ℂ → ℂ} (h : HighSeries c g) (hz : z ∈ seedDisk) (hn : z ≠ 0) :
    1/2 ≤ ‖g z‖ ∧ 1 ≤ ‖highPoint c g z‖ := by
  -- BEGIN PROOF
  have hre := lower_high_real h.analytic h.bound (high_start_one h.normalized) hz
  have hg : (1 : ℝ) / 2 ≤ ‖g z‖ := by linarith [Complex.re_le_norm (g z)]
  obtain ⟨hr, hrle⟩ := basin_range c
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hn
  have hsmall : ‖z‖ < 1 / 32 := mem_ball_zero_iff.mp hz
  have hdle : basinRadius c * ‖z‖ ≤ ‖z‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hrle hzpos.le
  refine ⟨hg, ?_⟩
  rw [highPoint, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  apply (le_div_iff₀ (mul_pos hr hzpos)).mpr
  linarith
  -- END PROOF

end LeanLibrary.HighPotential
