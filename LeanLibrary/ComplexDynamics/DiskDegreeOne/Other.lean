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

theorem other_near {U : Set ℂ} {f : ℂ → ℂ} {y : ℂ} (h : ProperToDisk U f)
    (hy : y ∈ unitBall) (hn : ¬ uniqueFiber U f y) :
    ∀ᶠ w in 𝓝 y, ¬ uniqueFiber U f w := by
  -- BEGIN PROOF
  by_cases hm : y ∈ f '' U
  · obtain ⟨x, hx, hxy⟩ := hm
    have hz : ∃ z ∈ U, f z = y ∧ z ≠ x := by
      by_contra hnone
      apply hn
      refine ⟨x, ⟨hx, hxy⟩, ?_⟩
      intro z hz
      by_contra hne
      exact hnone ⟨z, hz.1, hz.2, hne⟩
    obtain ⟨z, hz, hzy, hne⟩ := hz
    obtain ⟨V, ho, hv, _, hvf⟩ := two_images h hx hz hne.symm (hxy.trans hzy.symm)
    have hyv : y ∈ V := hxy ▸ hv
    filter_upwards [ho.mem_nhds hyv] with w hw
    exact hvf w hw
  · refine missing_near (nearby_fibers h hy isOpen_empty fun z hz he => ?_)
    exact (hm ⟨z, hz, he⟩).elim
  -- END PROOF

end LeanLibrary.DiskDegreeOne
