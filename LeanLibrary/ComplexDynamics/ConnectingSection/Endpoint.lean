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

theorem section_at {T : Set (ℂ × ℝ)} {E : ℂ → ℂ} {C W : Set ℂ} {r : ℝ}
    (hi : T ⊆ capFamily E W r) (ht : T.Finite) (hr : 0 < r)
    (hu : ∀ u ∈ C, ‖u‖ = 1) (hm : C ⊆ capUnion T) {u : ℂ} (hc : u ∈ C) :
    ∃ t ∈ Ioo (0 : ℝ) (1-r), radialIn u t ∈ capSection T C := by
  -- BEGIN PROOF
  obtain ⟨⟨v, s⟩, hs, hvu⟩ := (graph_bijective hi ht hr hu hm).surjOn hc
  change v = u at hvu
  subst v
  have hb := cap_graph_point hi ht (cap_union_open T) (hu u hc) (hm hc) hs.1.2 hs.2
  refine ⟨1-s, ⟨by linarith [hb.2.1], by linarith [hb.1]⟩, ⟨(u, s), hs, ?_⟩⟩
  change (s : ℂ) * u = radialIn u (1-s)
  rw [radialIn, sub_sub_cancel]
  -- END PROOF

end LeanLibrary.ConnectingSection
