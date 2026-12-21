module

public import LeanLibrary.ComplexDynamics.ShortOuterCuts.Budget
public import LeanLibrary.ComplexDynamics.ShortOuterCuts.Wolff
public import LeanLibrary.ComplexDynamics.ShortOuterCuts.Squared
public import LeanLibrary.ComplexDynamics.ShortOuterCuts.Threshold
public import LeanLibrary.ComplexDynamics.ShortOuterCuts.Analytic

public section
noncomputable section

namespace LeanLibrary.ShortOuterCuts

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

theorem short_outer_cut {K : Set ℂ} {f : ℂ → ℂ} {ε L : ℝ} (h : OuterMap K f)
    (he : 0 < ε) (hl : 1 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℂ, ‖u‖ = 1 → ∀ t : ℝ, 0 < t → t < δ →
      ∃ ρ ∈ Ioo t (L*t), ∀ z ∈ capArc u ρ, ∀ w ∈ capArc u ρ,
        dist (outerPoint K f z) (outerPoint K f w) < ε := by
  obtain ⟨η,hη,hb⟩ := wolff_budget he hl
  obtain ⟨r,hr,ht,hv⟩ := small_band_area h hη
  obtain ⟨ha,hi⟩ := outer_band_analytic h hr
  obtain ⟨δ,hd,hs⟩ := cut_threshold ht hl
  refine ⟨δ,hd,?_⟩
  intro u hu t hp hδ
  obtain ⟨ρ,hρ,hh⟩ := wolff_scale ha hi hl (hb _ hv) u hp
  refine ⟨ρ,hρ,?_⟩
  intro z hz w hw
  exact short_of_square he
    (chord_bound ha hu (hp.trans hρ.1) (hρ.2.trans (hs t hδ)) hz hw) hh

end LeanLibrary.ShortOuterCuts
