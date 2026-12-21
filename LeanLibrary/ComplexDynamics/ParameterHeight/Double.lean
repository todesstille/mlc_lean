module

public import LeanLibrary.ComplexDynamics.ParameterHeight.Defs

public section

namespace LeanLibrary.ParameterHeight

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights

theorem critical_height (c : ℂ) : parameterHeight c = 2*potential c 0 ∧
    basinRadius c ^ 2 = Real.exp (-parameterHeight c) := by
  -- BEGIN PROOF
  have he : parameterHeight c = 2 * potential c 0 := by
    simpa [parameterHeight, Function.iterate_one, quadraticMap_def] using quadratic_height c 0 1
  refine ⟨he, ?_⟩
  rw [basinRadius, pow_two, ← Real.exp_add, he]
  congr 1
  ring
  -- END PROOF

end LeanLibrary.ParameterHeight
