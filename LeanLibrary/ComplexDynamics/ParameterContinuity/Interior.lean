module

public import LeanLibrary.ComplexDynamics.ParameterContinuity.Defs

public section

namespace LeanLibrary.ParameterContinuity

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
open LeanLibrary.CriticalCoordinate

theorem critical_limit_mem {c z : ℂ} (hc : c ∈ escapingParameters) (hn : ‖z‖ = basinRadius c) :
    z ∈ puncturedBall := by
  -- BEGIN PROOF
  obtain ⟨hp, hl⟩ := radius_outside hc
  rw [← hn] at hp hl
  exact ⟨mem_ball_zero_iff.mpr hl, mem_singleton_iff.not.mpr (norm_pos_iff.mp hp)⟩
  -- END PROOF

end LeanLibrary.ParameterContinuity
