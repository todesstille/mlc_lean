module

public import LeanLibrary.ComplexDynamics.SectorComponents.Defs

public section

namespace LeanLibrary.SectorComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.ExternalInfinity LeanLibrary.ExteriorCollar LeanLibrary.BoundaryParametrization
open LeanLibrary.SectorProbe
open LeanLibrary.SectorBound
open LeanLibrary.TurnFactorization
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors
open LeanLibrary.SmallSectorOpposite
open LeanLibrary.ExternalCoordinate
open LeanLibrary.SectorBiholomorphism
open LeanLibrary.RayOrder
open LeanLibrary.ExteriorSector
open LeanLibrary.SectorCoordinates

theorem sector_witness {S T E : Set ℂ} {x : ℂ} (ho : IsOpen S) (ht : IsOpen T) (he : IsOpen E)
    (hd : Disjoint S T) (hs : x ∉ S) (hi : ∀ y, y ≠ x → y ∉ E → y ∈ S ∪ T)
    (hm : ∃ w ∈ E, w ≠ x) {U V : Set ℂ} (hu : IsOpen U) (hv : IsOpen V)
    (hc : S ⊆ U ∪ V) (hn : S ∩ (U ∩ V) = ∅) (ha : (S ∩ U).Nonempty) :
    (S ∩ E ∩ U).Nonempty := by
  -- BEGIN PROOF
  by_contra hno
  have hdis : Disjoint (S ∩ U) (E ∪ T ∪ (S ∩ V)) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hmem
    rcases hmem with (hzE | hzT) | hzV
    · exact hno ⟨z, ⟨hz.1, hzE⟩, hz.2⟩
    · exact Set.disjoint_left.mp hd hz.1 hzT
    · have hbad : z ∈ S ∩ (U ∩ V) := ⟨hz.1, hz.2, hzV.2⟩
      rw [hn] at hbad
      exact hbad
  have hcover : ({x}ᶜ : Set ℂ) ⊆ (S ∩ U) ∪ (E ∪ T ∪ (S ∩ V)) := by
    intro z hz
    by_cases hzE : z ∈ E
    · exact Or.inr (Or.inl (Or.inl hzE))
    rcases hi z (mem_singleton_iff.not.mp hz) hzE with hzS | hzT
    · rcases hc hzS with hzU | hzV
      · exact Or.inl ⟨hzS, hzU⟩
      · exact Or.inr (Or.inr ⟨hzS, hzV⟩)
    · exact Or.inr (Or.inl (Or.inr hzT))
  obtain ⟨z, hz⟩ := ha
  have hz' : (({x}ᶜ : Set ℂ) ∩ (S ∩ U)).Nonempty :=
    ⟨z, mem_singleton_iff.not.mpr (fun e => hs (e ▸ hz.1)), hz⟩
  have hsub := (punctured_plane x).subset_left_of_subset_union
    (ho.inter hu) ((he.union ht).union (ho.inter hv)) hdis hcover hz'
  obtain ⟨w, hw, hwx⟩ := hm
  exact Set.disjoint_left.mp hdis (hsub (mem_singleton_iff.not.mpr hwx))
    (Or.inl (Or.inl hw))
  -- END PROOF

end LeanLibrary.SectorComponents
