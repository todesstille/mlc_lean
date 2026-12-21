module

public import LeanLibrary.ComplexDynamics.CircularCuts.Defs

public section

namespace LeanLibrary.CircularCuts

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

theorem arc_preconnected {A : Set ℂ} {u : ℂ} {t : ℝ}
    (h : ∀ z ∈ A, ∀ w ∈ A, ∃ a b : ℝ, a ≤ b ∧ MapsTo (circleMap u t) (Icc a b) A ∧
      ((circleMap u t a = z ∧ circleMap u t b = w) ∨ (circleMap u t a = w ∧ circleMap u t b = z))) :
    IsPreconnected A := by
  -- BEGIN PROOF
  apply isPreconnected_of_forall_pair
  intro z hz w hw
  obtain ⟨a, b, hab, hm, hend⟩ := h z hz w hw
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  refine ⟨circleMap u t '' Icc a b, image_subset_iff.mpr hm, ?_, ?_,
    isPreconnected_Icc.image _ (continuous_circleMap u t).continuousOn⟩
  · rcases hend with hzw | hwz
    · exact ⟨a, ha, hzw.1⟩
    · exact ⟨b, hb, hwz.2⟩
  · rcases hend with hzw | hwz
    · exact ⟨b, hb, hzw.2⟩
    · exact ⟨a, ha, hwz.1⟩
  -- END PROOF

end LeanLibrary.CircularCuts
