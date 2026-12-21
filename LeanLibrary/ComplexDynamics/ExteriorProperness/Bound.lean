module

public import LeanLibrary.ComplexDynamics.ExteriorProperness.Defs

public section

namespace LeanLibrary.ExteriorProperness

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
open LeanLibrary.ParameterInfinity

theorem domain_bounded : Bornology.IsBounded exteriorDomain := by
  -- BEGIN PROOF
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 zero_mem_interior_mandelbrotSet
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := ε⁻¹)).subset ?_
  intro w hw
  apply mem_closedBall_zero_iff.mpr
  by_cases hn : w = 0
  · simpa only [hn, norm_zero] using inv_nonneg.mpr hε.le
  · have hw' : w = 0 ∨ w⁻¹ ∈ escapingParameters := hw
    have hesc := hw'.resolve_left hn
    have hdist : ε ≤ ‖w⁻¹‖ := le_of_not_gt fun hlt =>
      hesc (interior_subset (hball (mem_ball_zero_iff.mpr hlt)))
    rw [norm_inv] at hdist
    simpa only [inv_inv] using
      (inv_le_inv₀ (inv_pos.mpr (norm_pos_iff.mpr hn)) hε).2 hdist
  -- END PROOF

end LeanLibrary.ExteriorProperness
