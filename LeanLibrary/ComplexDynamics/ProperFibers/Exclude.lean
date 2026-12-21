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

theorem discarded_missed {U V : Set ℂ} {f : ℂ → ℂ} {r : ℝ} {y : ℂ}
    (hi : ∀ z ∈ U, f z = y → z ∈ V) (hk : IsCompact (f '' (lowSet U f r \ V))) :
    ∀ᶠ w in 𝓝 y, w ∉ f '' (lowSet U f r \ V) := by
  -- BEGIN PROOF
  have hn : y ∉ f '' (lowSet U f r \ V) := by
    rintro ⟨z, hz, he⟩
    exact hz.2 (hi z hz.1.1 he)
  exact hk.isClosed.isOpen_compl.mem_nhds hn
  -- END PROOF

end LeanLibrary.ProperFibers
