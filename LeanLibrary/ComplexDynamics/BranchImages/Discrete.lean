module

public import LeanLibrary.ComplexDynamics.BranchImages.Defs

public section

namespace LeanLibrary.BranchImages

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
open LeanLibrary.ExteriorProperness
open LeanLibrary.ProperDiskMap

theorem points_discrete {U : Set ℂ} {f : ℂ → ℂ}
    (hi : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, deriv f w ≠ 0) :
    IsDiscrete (branchPoints U f) := by
  -- BEGIN PROOF
  refine isDiscrete_iff_nhdsNE.mpr fun z hz => inf_principal_eq_bot.mpr ?_
  filter_upwards [hi z hz.1] with w hw
  exact fun hw' => hw hw'.2
  -- END PROOF

end LeanLibrary.BranchImages
