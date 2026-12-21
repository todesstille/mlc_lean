module

public import LeanLibrary.ComplexDynamics.DiskDegreeOne.Defs

public section

namespace LeanLibrary.DiskDegreeOne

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
open LeanLibrary.ProperFibers
open LeanLibrary.ConstantPortrait

theorem regular_local {U : Set ℂ} {f : ℂ → ℂ} {y : ℂ}
    (ha : uniqueFiber U f y → ∀ᶠ w in 𝓝 y, uniqueFiber U f w)
    (hb : ¬ uniqueFiber U f y → ∀ᶠ w in 𝓝 y, ¬ uniqueFiber U f w) :
    ∀ᶠ w in 𝓝[regularDisk U f] y, uniqueFiber U f y ↔ uniqueFiber U f w := by
  -- BEGIN PROOF
  by_cases hn : uniqueFiber U f y
  · exact ((ha hn).filter_mono nhdsWithin_le_nhds).mono
      (fun _ hw => ⟨fun _ => hw, fun _ => hn⟩)
  · exact ((hb hn).filter_mono nhdsWithin_le_nhds).mono
      (fun _ hw => ⟨fun h => (hn h).elim, fun h => (hw h).elim⟩)
  -- END PROOF

end LeanLibrary.DiskDegreeOne
