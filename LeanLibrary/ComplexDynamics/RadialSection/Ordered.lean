module

public import LeanLibrary.ComplexDynamics.RadialSection.Defs

public section

namespace LeanLibrary.RadialSection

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

theorem cap_graph_order {T : Set (ℂ × ℝ)} {E : ℂ → ℂ} {W : Set ℂ} {r : ℝ} {u : ℂ}
    (hi : T ⊆ capFamily E W r) (ht : T.Finite) (ho : IsOpen (capUnion T))
    (hu : ‖u‖ = 1) {s t : ℝ} (hs : 0 < s) (ht' : t ≤ 1)
    (hz : (s:ℂ)*u ∈ frontier (capUnion T)) (hw : (t:ℂ)*u ∈ frontier (capUnion T)) :
    t ≤ s := by
  -- BEGIN PROOF
  by_contra hn
  obtain ⟨p, hp, hzp⟩ := cap_closure ht (frontier_subset_closure hz)
  have hwp := cap_radial_order (hi hp).1 hu hs (lt_of_not_ge hn) ht' hzp
  have hm : (t : ℂ) * u ∈ capUnion T := Set.mem_iUnion₂_of_mem hp hwp
  exact hw.2 (ho.interior_eq.symm ▸ hm)
  -- END PROOF

end LeanLibrary.RadialSection
