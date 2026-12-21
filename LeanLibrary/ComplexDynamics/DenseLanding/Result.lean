module

public import LeanLibrary.ComplexDynamics.DenseLanding.Contact
public import LeanLibrary.ComplexDynamics.DenseLanding.Lens
public import LeanLibrary.ComplexDynamics.DenseLanding.Nested
public import LeanLibrary.ComplexDynamics.DenseLanding.Approach
public import LeanLibrary.ComplexDynamics.DenseLanding.Frontier

public section
noncomputable section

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

theorem landing_in_open {K W : Set ℂ} {f : ℂ → ℂ} {z : ℂ} (h : OuterMap K f)
    (hz : z ∈ frontier K) (ho : IsOpen W) (hw : z ∈ W) :
    ∃ u y : ℂ, ‖u‖ = 1 ∧ y ∈ K ∩ W ∧ RadialLimit (outerPoint K f) u y := by
  obtain ⟨a,y,hy,hd,hb⟩ := nearby_touch h.continuum.compact hz ho hw
  have ha : ShrinkingApproach K (approachLens a y) y :=
    ⟨hy.1,lens_connected hd,fun _ => inter_subset_left.trans hb,
      lens_antitone a y,lens_small a y⟩
  obtain ⟨u,hu⟩ := (approach_continuum h ha).nonempty
  have hl := approach_lands h ha hu
  exact ⟨u,y,hl.1,hy,hl.2⟩

end LeanLibrary.DenseLanding
