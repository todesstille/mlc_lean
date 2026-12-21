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

theorem two_images {U : Set ℂ} {f : ℂ → ℂ} {x z : ℂ}
    (h : ProperToDisk U f) (hx : x ∈ U) (hz : z ∈ U) (hne : x ≠ z) (he : f x = f z) :
    ∃ V : Set ℂ, IsOpen V ∧ f x ∈ V ∧ V ⊆ unitBall ∧ ∀ y ∈ V, ¬ uniqueFiber U f y := by
  -- BEGIN PROOF
  obtain ⟨A, B, hoA, hoB, hxA, hzB, hd⟩ := t2_separation hne
  refine ⟨f '' (U ∩ A) ∩ f '' (U ∩ B), ?_, ?_, ?_, ?_⟩
  · exact (open_on_domain h inter_subset_left (h.domain.inter hoA)).inter
      (open_on_domain h inter_subset_left (h.domain.inter hoB))
  · exact ⟨⟨x, ⟨hx, hxA⟩, rfl⟩, ⟨z, ⟨hz, hzB⟩, he.symm⟩⟩
  · rintro _ ⟨⟨w, hw, rfl⟩, _⟩
    exact h.maps hw.1
  · rintro y ⟨⟨a, ha, hay⟩, ⟨b, hb, hby⟩⟩ ⟨w, _, hu⟩
    have hab := (hu a ⟨ha.1, hay⟩).trans (hu b ⟨hb.1, hby⟩).symm
    exact Set.disjoint_left.mp hd ha.2 (hab.symm ▸ hb.2)
  -- END PROOF

end LeanLibrary.ProperFibers
