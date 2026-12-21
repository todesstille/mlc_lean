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

theorem radius_iff (c : ℂ) : basinRadius c = 1 ↔ c ∈ mandelbrotSet := by
  -- BEGIN PROOF
  rw [basinRadius, Real.exp_eq_one_iff, ← height_membership, (critical_height c).1]
  constructor <;> intro he <;> linarith
  -- END PROOF

end LeanLibrary.GreenContinuity
