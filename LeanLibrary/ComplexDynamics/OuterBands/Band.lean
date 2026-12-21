module

public import LeanLibrary.ComplexDynamics.OuterBands.Defs

public section

namespace LeanLibrary.OuterBands

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates

theorem band_punctured {r : ℝ} (hr : 0 < r) : outerBand r ⊆ puncturedBall := by
  -- BEGIN PROOF
  intro z hz
  have hn : 0 < ‖z‖ := hr.trans hz.1
  exact ⟨mem_ball_zero_iff.mpr hz.2, fun he => (norm_pos_iff.mp hn) (mem_singleton_iff.mp he)⟩
  -- END PROOF

end LeanLibrary.OuterBands
