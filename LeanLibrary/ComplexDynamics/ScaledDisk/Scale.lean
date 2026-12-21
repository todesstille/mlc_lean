module

public import LeanLibrary.ComplexDynamics.ScaledDisk.Defs

public section

namespace LeanLibrary.ScaledDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity

theorem height_double {c z : ℂ} (hz : z ≠ 0) (he : ‖radiusStep c z‖ = basinRadius c * ‖z‖^2) :
    targetHeight c (radiusStep c z) = 2*targetHeight c z := by
  -- BEGIN PROOF
  have hr : basinRadius c ≠ 0 := (basin_range c).1.ne'
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [targetHeight, he, Real.log_mul hr (pow_ne_zero _ hn), Real.log_pow, basinRadius,
    Real.log_exp, targetHeight]
  norm_num
  ring
  -- END PROOF

end LeanLibrary.ScaledDisk
