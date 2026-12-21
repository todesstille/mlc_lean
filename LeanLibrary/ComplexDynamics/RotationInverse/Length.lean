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

theorem inverse_length {b g : ℂ → ℂ} {r : ℝ} (h : MinusJet b r)
    (hi : InverseDisk b g (scaleR r)) {z : ℂ} (hx : g z ∈ ball (0 : ℂ) (scaleR r))
    (he : b (g z) = z) : ‖g z‖ ≤ 2 * ‖z‖ := by
  -- BEGIN PROOF
  have hr : 0 ≤ scaleR r := by unfold scaleR; positivity [h.pos]
  have hb := (hi.secants 0 (mem_closedBall_self hr) (g z) (ball_subset_closedBall hx)).1
  rw [h.zero, he, sub_zero, sub_zero] at hb
  linarith [norm_nonneg (g z)]
  -- END PROOF

end LeanLibrary.RotationInverse
