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

theorem constant_outside {w : ℂ} (hw : w ∉ exteriorDomain) : extendedRadius w = 1 := by
  -- BEGIN PROOF
  have hn : w ≠ 0 := fun h => hw (Or.inl h)
  have he : w⁻¹ ∉ escapingParameters := fun h => hw (Or.inr h)
  have hm : w⁻¹ ∈ mandelbrotSet := by
    simpa only [escapingParameters, mem_compl_iff, not_not] using he
  simp [extendedRadius, hn, (height_membership w⁻¹).mpr hm]
  -- END PROOF

end LeanLibrary.ExteriorProperness
