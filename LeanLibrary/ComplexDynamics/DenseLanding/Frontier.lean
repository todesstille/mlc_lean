module

public import LeanLibrary.ComplexDynamics.DenseLanding.Defs

public section

namespace LeanLibrary.DenseLanding

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates
open LeanLibrary.OuterBands
open MeasureTheory
open scoped ENNReal
open LeanLibrary.VanishingBandArea
open LeanLibrary.CircularCuts
open LeanLibrary.ShortOuterCuts
open LeanLibrary.RadialOscillation
open LeanLibrary.OutwardCaps
open LeanLibrary.RadialProbe
open LeanLibrary.RadialAccess
open LeanLibrary.DecreasingContinua
open LeanLibrary.ExteriorApproaches

theorem side_meets_frontier {K A B : Set ℂ} {x : ℂ} (hk : IsClosed K) (ha : IsOpen A) (hb : IsOpen B)
    (hh : K \ {x} ⊆ A ∪ B) (hd : Disjoint A B)
    (hi : (K \ {x} ∩ A).Nonempty) (hj : (K \ {x} ∩ B).Nonempty)
    (hp : IsPreconnected ({x}ᶜ : Set ℂ)) :
    ∃ z ∈ frontier K, z ∈ A := by
  -- BEGIN PROOF
  by_contra hn
  have hint : K ∩ A ⊆ interior K := by
    intro z hz
    by_contra hzi
    exact hn ⟨z, ⟨subset_closure hz.1, hzi⟩, hz.2⟩
  have hcov : ({x}ᶜ : Set ℂ) ⊆ (interior K ∩ A) ∪ (Kᶜ ∪ B) := by
    intro z hzx
    by_cases hzK : z ∈ K
    · rcases hh ⟨hzK, hzx⟩ with hza | hzb
      · exact Or.inl ⟨hint ⟨hzK, hza⟩, hza⟩
      · exact Or.inr (Or.inr hzb)
    · exact Or.inr (Or.inl hzK)
  have hdis : Disjoint (interior K ∩ A) (Kᶜ ∪ B) :=
    Set.disjoint_left.mpr fun _ hz hzo =>
      hzo.elim (fun h => h (interior_subset hz.1)) (Set.disjoint_left.mp hd hz.2)
  obtain ⟨a, ⟨haK, hax⟩, haA⟩ := hi
  obtain ⟨b, ⟨_, hbx⟩, hbB⟩ := hj
  have hsub := hp.subset_left_of_subset_union (isOpen_interior.inter ha)
    (hk.isOpen_compl.union hb) hdis hcov ⟨a, hax, hint ⟨haK, haA⟩, haA⟩
  exact Set.disjoint_left.mp hd (hsub hbx).2 hbB
  -- END PROOF

end LeanLibrary.DenseLanding
