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

theorem regular_at_finite {w : ℂ} (hw : w ∈ exteriorDomain) (hn : w ≠ 0) :
    AnalyticAt ℂ exteriorCoord w := by
  -- BEGIN PROOF
  have hw' : w = 0 ∨ w⁻¹ ∈ escapingParameters := hw
  have hi : AnalyticAt ℂ (fun z : ℂ => z⁻¹) w := analyticAt_inv hn
  refine ((parameter_analytic w⁻¹ (hw'.resolve_left hn)).comp hi).congr ?_
  have he : ∀ᶠ z : ℂ in 𝓝 w, z ≠ 0 := continuousAt_id.eventually_ne hn
  filter_upwards [he] with z hz
  simp [exteriorCoord, hz]
  -- END PROOF

end LeanLibrary.ParameterInfinity
