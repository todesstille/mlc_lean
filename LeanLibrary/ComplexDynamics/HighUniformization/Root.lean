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

theorem high_root {c u : ℂ} (hu : u ≠ 0) (hl : ‖u‖ < basinRadius c) :
    ∃ z ∈ puncturedBall, radiusStep c z = u := by
  -- BEGIN PROOF
  have hr := (basin_range c).1
  have hn : (basinRadius c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hm : u / (basinRadius c : ℂ) ∈ puncturedBall := by
    refine ⟨mem_ball_zero_iff.mpr ?_, Set.mem_singleton_iff.not.mpr (div_ne_zero hu hn)⟩
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
    exact hl
  obtain ⟨z, hz, he⟩ := disk_has_root hm
  refine ⟨z, hz, ?_⟩
  rw [radiusStep, he, mul_comm, div_mul_cancel₀ _ hn]
  -- END PROOF

end LeanLibrary.HighUniformization
