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

theorem inverse_slope {b g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hs : ‖g z‖ ≤ 2 * ‖z‖) (hd : ‖deriv b (g z) + 1‖ ≤ (8000/r) * ‖g z‖)
    (hv : ‖deriv g z + 1‖ ≤ 2 * ‖deriv b (g z) + 1‖) :
    ‖deriv g z + 1‖ ≤ lossR r * ‖z‖ := by
  -- BEGIN PROOF
  calc
    ‖deriv g z + 1‖ ≤ 2 * ‖deriv b (g z) + 1‖ := hv
    _ ≤ 2 * ((8000/r) * ‖g z‖) := by gcongr
    _ ≤ 2 * ((8000/r) * (2 * ‖z‖)) := by gcongr
    _ = lossR r * ‖z‖ := by unfold lossR; ring
  -- END PROOF

end LeanLibrary.RotationInverse
