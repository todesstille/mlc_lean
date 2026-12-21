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

theorem dense_onto {U : Set ℂ} {f : ℂ → ℂ} (h : ProperToDisk U f)
    (hu : ∀ y ∈ regularDisk U f, uniqueFiber U f y) :
    SurjOn f U unitBall := by
  -- BEGIN PROOF
  intro y hy
  by_contra hm
  have he := missing_near (nearby_fibers h hy isOpen_empty fun z hz he =>
    (hm ⟨z, hz, he⟩).elim)
  obtain ⟨V, hV, ho, hyv⟩ := _root_.eventually_nhds_iff.mp he
  have hb : IsOpen unitBall := isOpen_ball
  obtain ⟨z, hz, hr⟩ := regular_dense h (ho.inter hb) inter_subset_right ⟨y, hyv, hy⟩
  exact hV z hz.1 (hu z hr)
  -- END PROOF

end LeanLibrary.DiskDegreeOne
