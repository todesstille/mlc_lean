module

public import LeanLibrary.ComplexDynamics.ParameterInfinity.Defs

public section

namespace LeanLibrary.ParameterInfinity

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
open LeanLibrary.ParameterContinuity
open LeanLibrary.CriticalProduct
open LeanLibrary.ParameterRoots
open LeanLibrary.ParameterAnalyticity

theorem infinity_disk : ball (0 : ℂ) (1/2) ⊆ exteriorDomain := by
  -- BEGIN PROOF
  intro w hw
  change w = 0 ∨ w⁻¹ ∈ escapingParameters
  by_cases hz : w = 0
  · exact Or.inl hz
  · right
    intro hm
    have hlt : ‖w‖ < (2 : ℝ)⁻¹ := by
      simpa only [one_div] using mem_ball_zero_iff.mp hw
    have hbig : 2 < ‖w⁻¹‖ := by
      rw [norm_inv]
      exact (lt_inv_comm₀ (by norm_num) (norm_pos_iff.mpr hz)).mpr hlt
    exact hbig.not_ge (norm_le_two_of_mem_mandelbrotSet hm)
  -- END PROOF

end LeanLibrary.ParameterInfinity
