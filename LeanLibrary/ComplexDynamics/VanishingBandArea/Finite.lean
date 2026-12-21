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

theorem band_finite {K : Set ℂ} {f : ℂ → ℂ} {r R : ℝ}
    (hb : MapsTo (outerPoint K f) (outerBand r) (ball (0 : ℂ) R)) :
    volume (bandImage K f r 0) ≠ ∞ := by
  -- BEGIN PROOF
  have he : thinRadius r 0 = r := by simp [thinRadius]
  have hi : bandImage K f r 0 ⊆ ball (0 : ℂ) R := by
    unfold bandImage
    rw [he]
    exact image_subset_iff.mpr hb
  exact ((measure_mono hi).trans_lt measure_ball_lt_top).ne
  -- END PROOF

end LeanLibrary.VanishingBandArea
