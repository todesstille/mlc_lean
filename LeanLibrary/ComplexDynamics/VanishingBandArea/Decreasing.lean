module

public import LeanLibrary.ComplexDynamics.VanishingBandArea.Defs

public section

namespace LeanLibrary.VanishingBandArea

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

theorem band_antitone {K : Set ℂ} {f : ℂ → ℂ} {r : ℝ} (hm : Monotone (thinRadius r)) :
    Antitone (bandImage K f r) := by
  -- BEGIN PROOF
  intro i j hij
  unfold bandImage
  apply image_mono
  intro z hz
  exact ⟨(hm hij).trans_lt hz.1, hz.2⟩
  -- END PROOF

end LeanLibrary.VanishingBandArea
