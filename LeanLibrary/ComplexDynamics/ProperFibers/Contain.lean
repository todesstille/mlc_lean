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

theorem fiber_contained {U V : Set ℂ} {f : ℂ → ℂ} {r : ℝ} {y : ℂ}
    (hl : ∀ᶠ w in 𝓝 y, ‖w‖ ≤ r)
    (hm : ∀ᶠ w in 𝓝 y, w ∉ f '' (lowSet U f r \ V)) :
    ∀ᶠ w in 𝓝 y, ∀ z ∈ U, f z = w → z ∈ V := by
  -- BEGIN PROOF
  filter_upwards [hl, hm] with w hw hn
  intro z hz hfw
  by_contra hv
  have hle : ‖f z‖ ≤ r := hfw.symm ▸ hw
  exact hn ⟨z, ⟨⟨hz, hle⟩, hv⟩, hfw⟩
  -- END PROOF

end LeanLibrary.ProperFibers
