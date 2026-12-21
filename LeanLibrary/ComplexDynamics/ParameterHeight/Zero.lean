module

public import LeanLibrary.ComplexDynamics.ParameterHeight.Defs

public section

namespace LeanLibrary.ParameterHeight

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights

theorem height_membership (c : ℂ) :
    parameterHeight c = 0 ↔ c ∈ mandelbrotSet := by
  -- BEGIN PROOF
  rw [parameterHeight, potential_zero, mem_mandelbrotSet_iff]
  simpa only [iterate_one, quadraticMap_zero_right, filled] using
    LeanLibrary.TrappedReturn.filled_iter_iff c 0 1
  -- END PROOF

end LeanLibrary.ParameterHeight
