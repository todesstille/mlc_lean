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

theorem log_margin {u : ℝ} (hl : 1/2 ≤ u) (hh : u ≤ 4) : |Real.log u| ≤ Real.log 4 := by
  -- BEGIN PROOF
  apply abs_le.mpr
  constructor
  · rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by linarith : (4 : ℝ)⁻¹ ≤ u)
  · exact Real.log_le_log (by linarith) hh
  -- END PROOF

end LeanLibrary.HighPotential
