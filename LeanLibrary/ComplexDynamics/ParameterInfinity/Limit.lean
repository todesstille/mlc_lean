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

theorem critical_to_origin (he : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖criticalCoord w⁻¹‖ ≤ Real.sqrt (2*‖w‖)) :
    Tendsto (fun w : ℂ => criticalCoord w⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  -- BEGIN PROOF
  have hc : Continuous (fun w : ℂ => Real.sqrt (2 * ‖w‖)) :=
    Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)
  apply squeeze_zero_norm' he
  simpa using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  -- END PROOF

end LeanLibrary.ParameterInfinity
