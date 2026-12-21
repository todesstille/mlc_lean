module

public import LeanLibrary.ComplexDynamics.CriticalCoordinate.Defs

public section

namespace LeanLibrary.CriticalCoordinate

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
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability

theorem critical_above {c : ℂ} (hc : c ∈ escapingParameters) : c ∈ aboveCritical c := by
  -- BEGIN PROOF
  have hr : Real.exp (-potential c 0) < 1 := (radius_outside hc).2
  have hp := Real.exp_lt_one_iff.mp hr
  change potential c 0 < parameterHeight c
  rw [(critical_height c).1]
  linarith
  -- END PROOF

end LeanLibrary.CriticalCoordinate
