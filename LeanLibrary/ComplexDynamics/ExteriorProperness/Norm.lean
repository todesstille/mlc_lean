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

theorem exterior_modulus {w : ℂ} (hw : w ∈ exteriorDomain) : ‖exteriorCoord w‖ = extendedRadius w := by
  -- BEGIN PROOF
  by_cases hn : w = 0
  · simp [hn, exteriorCoord, extendedRadius]
  · have he : w = 0 ∨ w⁻¹ ∈ escapingParameters := hw
    simpa [exteriorCoord, extendedRadius, hn] using parameter_modulus (he.resolve_left hn)
  -- END PROOF

end LeanLibrary.ExteriorProperness
