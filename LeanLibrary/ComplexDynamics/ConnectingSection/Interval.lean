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

theorem two_radial_tails {E : ℂ → ℂ} {A B : Set ℂ} {u v y z : ℂ}
    (ha : IsOpen A) (hb : IsOpen B) (hy : y ∈ A) (hz : z ∈ B)
    (hl : RadialLimit E u y) (hr : RadialLimit E v z) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ t ∈ Ioo (0 : ℝ) (1-r), E (radialIn u t) ∈ A) ∧
      (∀ t ∈ Ioo (0 : ℝ) (1-r), E (radialIn v t) ∈ B) := by
  -- BEGIN PROOF
  obtain ⟨a, ha0, hA⟩ := radial_inside hl ha hy
  obtain ⟨b, hb0, hB⟩ := radial_inside hr hb hz
  let d : ℝ := min (1/2) (min a b)
  have hd : 0 < d := lt_min (by norm_num) (lt_min ha0 hb0)
  have hd1 : d ≤ 1/2 := min_le_left _ _
  have hab : d ≤ min a b := min_le_right _ _
  refine ⟨1-d, by linarith, by linarith, ?_, ?_⟩
  · intro t ht
    have htd : t < d := by linarith only [ht.2]
    exact hA t ht.1 (htd.trans_le (hab.trans (min_le_left _ _)))
  · intro t ht
    have htd : t < d := by linarith only [ht.2]
    exact hB t ht.1 (htd.trans_le (hab.trans (min_le_right _ _)))
  -- END PROOF

end LeanLibrary.ConnectingSection
