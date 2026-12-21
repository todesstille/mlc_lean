module

public import LeanLibrary.ComplexDynamics.HighUniformization.Defs

public section

namespace LeanLibrary.HighUniformization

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

theorem less_than_radius {c z : ℂ} (hz : z ≠ 0) (hh : parameterHeight c < targetHeight c z) :
    ‖z‖ < basinRadius c := by
  -- BEGIN PROOF
  rw [(critical_height c).1, targetHeight] at hh
  have hlog : Real.log ‖z‖ < -potential c 0 := by linarith
  simpa only [Real.exp_log (norm_pos_iff.mpr hz), basinRadius] using Real.exp_lt_exp.mpr hlog
  -- END PROOF

end LeanLibrary.HighUniformization
