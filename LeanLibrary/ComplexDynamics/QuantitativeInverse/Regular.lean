module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Defs

public section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

theorem deriv_separation {v : ℂ → ℂ} {r : ℝ} (h : Controlled v r)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) :
    3/4 ≤ ‖deriv v z‖ ∧ ‖deriv v z‖ ≤ 4 := by
  -- BEGIN PROOF
  have hv := h.variation z hz
  have hz0 := norm_sub_norm_le (deriv v z) (deriv v 0)
  have h0z := norm_sub_norm_le (deriv v 0) (deriv v z)
  rw [norm_sub_rev (deriv v 0) (deriv v z)] at h0z
  constructor
  · linarith [h.lower]
  · linarith [h.upper]
  -- END PROOF

end LeanLibrary.QuantitativeInverse
