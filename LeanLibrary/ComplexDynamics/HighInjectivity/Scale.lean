module

public import LeanLibrary.ComplexDynamics.HighInjectivity.Defs

public section

namespace LeanLibrary.HighInjectivity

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
open LeanLibrary.HighPotential

theorem pole_scale (c : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    (basinRadius c : ℂ) * highPoint c g z = externalPoint g z := by
  -- BEGIN PROOF
  have hr : (basinRadius c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (basin_range c).1.ne'
  rw [highPoint, externalPoint, div_mul_eq_div_div_swap, mul_comm, div_mul_cancel₀ _ hr]
  -- END PROOF

end LeanLibrary.HighInjectivity
