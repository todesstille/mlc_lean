module

public import LeanLibrary.ComplexDynamics.ProperFibers.Defs

public section

namespace LeanLibrary.ProperFibers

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
open LeanLibrary.BranchImages
open LeanLibrary.RegularDisk

theorem missing_near {U : Set ℂ} {f : ℂ → ℂ} {y : ℂ}
    (hh : ∀ᶠ w in 𝓝 y, ∀ z ∈ U, f z = w → z ∈ (∅ : Set ℂ)) :
    ∀ᶠ w in 𝓝 y, ¬ uniqueFiber U f w := by
  -- BEGIN PROOF
  filter_upwards [hh] with w hw
  rintro ⟨z, ⟨hz, he⟩, _⟩
  exact hw z hz he
  -- END PROOF

end LeanLibrary.ProperFibers
