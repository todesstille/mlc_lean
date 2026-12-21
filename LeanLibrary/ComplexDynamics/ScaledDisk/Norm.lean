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

theorem step_norm (c z : ℂ) : ‖radiusStep c z‖ = basinRadius c * ‖z‖^2 := by
  -- BEGIN PROOF
  rw [radiusStep, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (basin_range c).1]
  -- END PROOF

end LeanLibrary.ScaledDisk
