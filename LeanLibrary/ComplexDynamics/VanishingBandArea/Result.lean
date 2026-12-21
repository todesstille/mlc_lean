module

public import LeanLibrary.ComplexDynamics.VanishingBandArea.Radii
public import LeanLibrary.ComplexDynamics.VanishingBandArea.Open
public import LeanLibrary.ComplexDynamics.VanishingBandArea.Decreasing
public import LeanLibrary.ComplexDynamics.VanishingBandArea.Empty
public import LeanLibrary.ComplexDynamics.VanishingBandArea.Finite
public import LeanLibrary.ComplexDynamics.VanishingBandArea.Limit

public section
noncomputable section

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

theorem small_band_area {K : Set ℂ} {f : ℂ → ℂ} (h : OuterMap K f)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ volume (outerPoint K f '' outerBand r) < ε := by
  obtain ⟨r,R,hr,ht,_,hb⟩ := outer_band_small h
  obtain ⟨hm,hl,hs⟩ := thin_radius hr ht
  have hp := fun n => hr.trans_le (hs n).1
  have hv := area_to_zero (S := bandImage K f r) (fun n => band_image_open h (hp n))
    (band_antitone hm) (band_finite hb) (band_empty h hr hl (fun n => (hs n).1))
  obtain ⟨n,hn⟩ := (hv.eventually (gt_mem_nhds he)).exists
  exact ⟨_,hp n,(hs n).2,hn⟩

end LeanLibrary.VanishingBandArea
