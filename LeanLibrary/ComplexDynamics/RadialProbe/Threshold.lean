module

public import LeanLibrary.ComplexDynamics.RadialProbe.Defs

public section

namespace LeanLibrary.RadialProbe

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

theorem probe_threshold {r δ D : ℝ} (hr : r < 1) (hd : 0 < δ) (hp : 0 < D) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1/4 ∧ t < D ∧ 4*t < δ ∧ 3*t < 1-r := by
  -- BEGIN PROOF
  let q : ℝ := min (1/4) (min D (min (δ/4) ((1-r)/3)))
  have hq : 0 < q := by
    refine lt_min (by norm_num) (lt_min hp (lt_min ?_ ?_))
    · linarith
    · linarith
  filter_upwards [Ioo_mem_nhdsGT hq] with t ht
  have h1 : t < 1/4 := ht.2.trans_le (min_le_left _ _)
  have h2 : t < min D (min (δ/4) ((1-r)/3)) := ht.2.trans_le (min_le_right _ _)
  have h3 := h2.trans_le (min_le_right _ _)
  have h4 : t < δ/4 := h3.trans_le (min_le_left _ _)
  have h5 : t < (1-r)/3 := h3.trans_le (min_le_right _ _)
  exact ⟨ht.1, h1, h2.trans_le (min_le_left _ _), by linarith, by linarith⟩
  -- END PROOF

end LeanLibrary.RadialProbe
