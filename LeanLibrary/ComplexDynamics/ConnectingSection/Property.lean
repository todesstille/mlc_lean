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

theorem section_properties {T : Set (ℂ × ℝ)} {E : ℂ → ℂ} {C W : Set ℂ} {r : ℝ}
    (hi : T ⊆ capFamily E W r) (ht : T.Finite)
    (hu : ∀ u ∈ C, ‖u‖ = 1) (hm : C ⊆ capUnion T) :
    capSection T C ⊆ outerBand r ∧ MapsTo E (capSection T C) W := by
  -- BEGIN PROOF
  have hpoint : ∀ z ∈ capSection T C, z ∈ outerBand r ∧ E z ∈ W := by
    rintro z ⟨⟨u, s⟩, hp, rfl⟩
    have hc : u ∈ C := hp.1.1
    have hs : s ∈ Icc (0 : ℝ) 1 := hp.1.2
    have hf : (s : ℂ) * u ∈ frontier (capUnion T) := hp.2
    obtain ⟨hrs, hs1, hE⟩ := cap_graph_point hi ht (cap_union_open T) (hu u hc) (hm hc) hs hf
    refine ⟨?_, hE⟩
    change r < ‖(s : ℂ) * u‖ ∧ ‖(s : ℂ) * u‖ < 1
    rw [norm_mul, Complex.norm_of_nonneg hs.1, hu u hc, mul_one]
    exact ⟨hrs, hs1⟩
  refine ⟨?_, ?_⟩
  · intro z hz
    exact (hpoint z hz).1
  · intro z hz
    exact (hpoint z hz).2
  -- END PROOF

end LeanLibrary.ConnectingSection
