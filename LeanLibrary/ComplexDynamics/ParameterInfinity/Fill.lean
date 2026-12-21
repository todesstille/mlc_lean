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

theorem regular_at_infinity (he : ∀ᶠ w : ℂ in 𝓝[≠] 0, AnalyticAt ℂ exteriorCoord w)
    (hd : HasDerivAt exteriorCoord 1 0) : AnalyticAt ℂ exteriorCoord 0 := by
  -- BEGIN PROOF
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (he.mono fun _ hw => hw.differentiableAt) hd.continuousAt
  -- END PROOF

end LeanLibrary.ParameterInfinity
