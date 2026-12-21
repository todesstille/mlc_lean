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

theorem seed_log {c z : ℂ} {g : ℂ → ℂ} (hz : z ≠ 0) (hn : 1/2 ≤ ‖g z‖)
    (hp : 1 ≤ ‖highPoint c g z‖) :
    logSize (highPoint c g z) = targetHeight c z + Real.log ‖g z‖ := by
  -- BEGIN PROOF
  have hr := (basin_range c).1
  have hzn := norm_ne_zero_iff.mpr hz
  have hgn : ‖g z‖ ≠ 0 := by linarith
  rw [logSize, max_eq_right hp, highPoint, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Real.log_div hgn (mul_ne_zero hr.ne' hzn),
    Real.log_mul hr.ne' hzn, basinRadius, Real.log_exp, targetHeight]
  ring
  -- END PROOF

end LeanLibrary.HighPotential
