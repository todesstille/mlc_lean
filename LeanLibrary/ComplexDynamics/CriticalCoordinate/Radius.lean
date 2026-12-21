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

theorem critical_norm {c z : ℂ} (hz : z ∈ puncturedBall) (he : highPoint c (basinSeries c) z = c) :
    ‖z‖ = basinRadius c := by
  -- BEGIN PROOF
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (Set.mem_singleton_iff.not.mp hz.2)
  have hh := high_potential (basin_series c) hz
  rw [he, targetHeight] at hh
  have hc : potential c c = 2 * potential c 0 := (critical_height c).1
  have heq : Real.log ‖z‖ = -potential c 0 := by linarith
  rw [basinRadius, ← heq, Real.exp_log hn]
  -- END PROOF

end LeanLibrary.CriticalCoordinate
