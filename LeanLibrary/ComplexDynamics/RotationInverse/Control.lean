module

public import LeanLibrary.ComplexDynamics.RotationInverse.Defs

public section

namespace LeanLibrary.RotationInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation

theorem jet_control {b : ℂ → ℂ} {r : ℝ} (h : MinusJet b r)
    (hd : ∀ z ∈ closedBall (0 : ℂ) (scaleR r), ‖deriv b z + 1‖ ≤ (8000/r) * ‖z‖) :
    Controlled b (scaleR r) := by
  -- BEGIN PROOF
  have hr := h.pos
  have hscale : scaleR r < r := by unfold scaleR; linarith
  refine ⟨div_pos hr (by norm_num), h.analytic.mono (closedBall_subset_ball hscale),
    ?_, ?_, ?_⟩
  · rw [h.jet.deriv]
    simp
  · rw [h.jet.deriv]
    norm_num
  · intro z hz
    have hz' : ‖z‖ ≤ scaleR r := by simpa [mem_closedBall, dist_zero_right] using hz
    rw [h.jet.deriv, sub_neg_eq_add]
    calc
      ‖deriv b z + 1‖ ≤ (8000 / r) * ‖z‖ := hd z hz
      _ ≤ (8000 / r) * scaleR r := mul_le_mul_of_nonneg_left hz' (by positivity)
      _ ≤ 1 / 4 := by
        rw [scaleR]
        field_simp [hr.ne']
        linarith
  -- END PROOF

end LeanLibrary.RotationInverse
