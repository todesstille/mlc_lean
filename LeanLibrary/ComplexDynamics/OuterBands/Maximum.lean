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

theorem compact_coordinate_gap {K L : Set ℂ} {f : ℂ → ℂ} (h : OuterMap K f)
    (hk : IsCompact L) (hi : L ⊆ invDomain K) (hn : L.Nonempty) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ L, ‖f z‖ ≤ r := by
  -- BEGIN PROOF
  have hc : ContinuousOn (fun z => ‖f z‖) L :=
    (h.normalized.differentiableOn.continuousOn.mono hi).norm
  obtain ⟨z, hz, hm⟩ := hk.exists_isMaxOn hn hc
  have hr : ‖f z‖ < 1 := mem_ball_zero_iff.mp (h.normalized.bijOn.mapsTo (hi hz))
  refine ⟨(‖f z‖ + 1) / 2, by linarith [norm_nonneg (f z)], by linarith, ?_⟩
  intro w hw
  exact (show ‖f w‖ ≤ ‖f z‖ from hm hw).trans (by linarith)
  -- END PROOF

end LeanLibrary.OuterBands
