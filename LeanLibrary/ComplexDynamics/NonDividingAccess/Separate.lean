module

public import LeanLibrary.ComplexDynamics.NonDividingAccess.Defs

public section

namespace LeanLibrary.NonDividingAccess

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
open LeanLibrary.DenseLanding
open LeanLibrary.SafeCaps
open LeanLibrary.RadialSection
open LeanLibrary.ConnectingSection
open LeanLibrary.DynamicalRays LeanLibrary.SectorCoordinates LeanLibrary.SectorProbe LeanLibrary.WindowPullback LeanLibrary.SectorExterior

theorem disjoint_separation {K : Set ℂ} {x : ℂ} (h : ¬ IsPreconnected (K \ {x})) :
    ∃ A B : Set ℂ, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ K \ {x} ⊆ A ∪ B ∧
      (K \ {x} ∩ A).Nonempty ∧ (K \ {x} ∩ B).Nonempty ∧ x ∉ A ∧ x ∉ B := by
  -- BEGIN PROOF
  let S := K \ {x}
  have hsplit : ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ S ⊆ U ∪ V ∧
      (S ∩ U).Nonempty ∧ (S ∩ V).Nonempty ∧ ¬(S ∩ (U ∩ V)).Nonempty := by
    by_contra hn
    apply h
    intro U V hU hV hcov hu hv
    by_contra huv
    exact hn ⟨U, V, hU, hV, hcov, hu, hv, huv⟩
  obtain ⟨U, V, hU, hV, hcov, hu, hv, huv⟩ := hsplit
  have hcU : closure (S ∩ U) ⊆ Vᶜ :=
    closure_minimal (fun z hz hzV => huv ⟨z, hz.1, hz.2, hzV⟩) hV.isClosed_compl
  have hcV : closure (S ∩ V) ⊆ Uᶜ :=
    closure_minimal (fun z hz hzU => huv ⟨z, hz.1, hzU, hz.2⟩) hU.isClosed_compl
  obtain ⟨A, B, hA, hB, hsA, hsB, hd⟩ :=
    separatedNhds_iff_disjoint.mpr (completely_normal (s := S ∩ U) (t := S ∩ V)
      (Set.disjoint_left.mpr fun _ hz hV' => hcU hz hV'.2)
      (Set.disjoint_left.mpr fun _ hU' hz => hcV hz hU'.2))
  refine ⟨A \ {x}, B \ {x}, hA.sdiff isClosed_singleton, hB.sdiff isClosed_singleton,
    hd.mono Set.sdiff_subset Set.sdiff_subset, ?_, ?_, ?_,
    fun hx => hx.2 (mem_singleton x), fun hx => hx.2 (mem_singleton x)⟩
  · intro z hz
    rcases hcov hz with hzU | hzV
    · exact Or.inl ⟨hsA ⟨hz, hzU⟩, hz.2⟩
    · exact Or.inr ⟨hsB ⟨hz, hzV⟩, hz.2⟩
  · obtain ⟨z, hz, hzU⟩ := hu
    exact ⟨z, hz, hsA ⟨hz, hzU⟩, hz.2⟩
  · obtain ⟨z, hz, hzV⟩ := hv
    exact ⟨z, hz, hsB ⟨hz, hzV⟩, hz.2⟩
  -- END PROOF

end LeanLibrary.NonDividingAccess
