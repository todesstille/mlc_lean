module

public import LeanLibrary.ComplexDynamics.ConnectingSection.Defs

public section

namespace LeanLibrary.ConnectingSection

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

theorem section_no_split {E : ℂ → ℂ} {I A B : Set ℂ} {u v : ℂ} {r : ℝ} (hc : IsConnected I)
    (he : ContinuousOn E I) (hm : MapsTo E I (A ∪ B))
    (ha : IsOpen A) (hb : IsOpen B) (hd : Disjoint A B)
    (hu : ∃ t ∈ Ioo (0 : ℝ) (1-r), radialIn u t ∈ I)
    (hv : ∃ t ∈ Ioo (0 : ℝ) (1-r), radialIn v t ∈ I)
    (hl : ∀ t ∈ Ioo (0 : ℝ) (1-r), E (radialIn u t) ∈ A)
    (hr : ∀ t ∈ Ioo (0 : ℝ) (1-r), E (radialIn v t) ∈ B) : False := by
  -- BEGIN PROOF
  obtain ⟨t, ht, htI⟩ := hu
  obtain ⟨s, hs, hsI⟩ := hv
  have hp := hc.isPreconnected.image E he
  rcases IsPreconnected.subset_or_subset ha hb hd (image_subset_iff.mpr hm) hp with hA | hB
  · exact Set.disjoint_left.mp hd (hA (mem_image_of_mem E hsI)) (hr s hs)
  · exact Set.disjoint_left.mp hd (hl t ht) (hB (mem_image_of_mem E htI))
  -- END PROOF

end LeanLibrary.ConnectingSection
