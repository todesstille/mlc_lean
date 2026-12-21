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

theorem compact_inverse_far {U : Set ℂ} (ho : IsOpen U) (hz : (0 : ℂ) ∈ U) :
    IsCompact (invDomain U) := by
  -- BEGIN PROOF
  have he : (invDomain U)ᶜ = invertRegion U := by
    ext z
    change (¬ (z = 0 ∨ z⁻¹ ∉ U)) ↔ z ≠ 0 ∧ z⁻¹ ∈ U
    simp only [not_or, not_not]
  have hc : IsClosed (invDomain U) := isOpen_compl_iff.mp (he ▸ inversion_open ho)
  obtain ⟨ε, hε, hU⟩ := Metric.isOpen_iff.mp ho 0 hz
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨hc, (isBounded_closedBall (x := (0 : ℂ)) (r := ε⁻¹)).subset ?_⟩
  intro z hzD
  rw [mem_closedBall_zero_iff]
  rcases hzD with h0 | hn
  · rw [h0, norm_zero]
    exact (inv_pos.mpr hε).le
  · by_contra! hbig
    have hpos : 0 < ‖z‖ := (inv_pos.mpr hε).trans hbig
    apply hn (hU ?_)
    rw [mem_ball_zero_iff, norm_inv]
    exact (inv_lt_comm₀ hpos hε).mpr hbig
  -- END PROOF

end LeanLibrary.OuterBands
