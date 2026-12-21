module

public import LeanLibrary.ComplexDynamics.GreenContinuity.Defs

public section

namespace LeanLibrary.GreenContinuity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError

theorem exterior_radius {c : ℂ} (hc : c ∉ mandelbrotSet)
    (he : basinRadius c = 1 ↔ c ∈ mandelbrotSet) :
    0 < basinRadius c ∧ basinRadius c < 1 := by
  -- BEGIN PROOF
  obtain ⟨hp, hl⟩ := basin_range c
  exact ⟨hp, lt_of_le_of_ne hl (fun h => hc (he.mp h))⟩
  -- END PROOF

end LeanLibrary.GreenContinuity
