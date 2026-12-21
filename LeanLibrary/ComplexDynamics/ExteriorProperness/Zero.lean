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

theorem exterior_zero {w : ℂ} (hw : w ∈ exteriorDomain) : exteriorCoord w = 0 ↔ w = 0 := by
  -- BEGIN PROOF
  by_cases hn : w = 0
  · simp [hn, exteriorCoord]
  · have hw' : w = 0 ∨ w⁻¹ ∈ escapingParameters := hw
    have hc : parameterCoord w⁻¹ ≠ 0 :=
      fun he => (parameter_maps (hw'.resolve_left hn)).2 (mem_singleton_iff.mpr he)
    simp [exteriorCoord, hn, hc]
  -- END PROOF

end LeanLibrary.ExteriorProperness
