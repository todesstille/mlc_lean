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

theorem inverse_error {b g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ} (he : b (g z) = z)
    (hs : ‖g z‖ ≤ 2 * ‖z‖) (hv : ‖b (g z) + g z‖ ≤ (8000/r) * ‖g z‖ ^ 2) :
    ‖g z + z‖ ≤ lossR r * ‖z‖ ^ 2 := by
  -- BEGIN PROOF
  rw [he, add_comm z (g z)] at hv
  calc
    ‖g z + z‖ ≤ (8000/r) * ‖g z‖^2 := hv
    _ ≤ (8000/r) * (2 * ‖z‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) (by positivity)
    _ = lossR r * ‖z‖^2 := by unfold lossR; ring
  -- END PROOF

end LeanLibrary.RotationInverse
