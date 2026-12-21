module

public import LeanLibrary.ComplexDynamics.ShortOuterCuts.Defs

public section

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

theorem cut_threshold {r L : ℝ} (hr : r < 1) (hl : 1 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t < δ → L*t < 1-r := by
  -- BEGIN PROOF
  have hL : 0 < L := zero_lt_one.trans hl
  refine ⟨(1 - r) / L, div_pos (sub_pos.mpr hr) hL, fun t ht => ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hL).mp ht
  -- END PROOF

end LeanLibrary.ShortOuterCuts
