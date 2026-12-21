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

theorem dense_injective {U : Set ℂ} {f : ℂ → ℂ} (h : ProperToDisk U f)
    (hu : ∀ y ∈ regularDisk U f, uniqueFiber U f y) :
    InjOn f U := by
  -- BEGIN PROOF
  intro x hx z hz he
  by_contra hne
  obtain ⟨V, ho, hm, hs, hn⟩ := two_images h hx hz hne he
  obtain ⟨y, hy, hr⟩ := regular_dense h ho hs ⟨f x, hm⟩
  exact hn y hy (hu y hr)
  -- END PROOF

end LeanLibrary.DiskDegreeOne
