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

theorem high_nonzero {c w : ℂ} (hw : w ∈ aboveCritical c) : w ≠ 0 := by
  -- BEGIN PROOF
  rintro rfl
  exact (lt_irrefl (potential c 0)) hw
  -- END PROOF

end LeanLibrary.HighPotential
