module

public import LeanLibrary.ComplexDynamics.LiftIncrement.Defs

public section

namespace LeanLibrary.LiftIncrement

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
open LeanLibrary.TwistedDomains LeanLibrary.CylinderProjection
open LeanLibrary.FixedPointFactor

theorem denom_bound {z u : ℂ} (hz : z ∈ localDisk) (hu : ‖u‖ ≤ 16) :
    1/2 ≤ ‖1 + z*u‖ ∧ 1 + z*u ≠ 0 := by
  -- BEGIN PROOF
  have hz' : ‖z‖ < (1 : ℝ) / 1000000 / 4 := by
    simpa [localDisk, radius, mem_ball, dist_zero_right] using hz
  have hzu : ‖z * u‖ ≤ 1 / 2 := by
    rw [norm_mul]
    calc
      ‖z‖ * ‖u‖ ≤ ‖z‖ * 16 := mul_le_mul_of_nonneg_left hu (norm_nonneg z)
      _ ≤ 1 / 2 := by linarith
  have htri := norm_sub_norm_le (1 : ℂ) (-(z * u))
  rw [norm_one, norm_neg, sub_neg_eq_add] at htri
  have hlower : (1 : ℝ) / 2 ≤ ‖1 + z * u‖ := by linarith
  exact ⟨hlower, norm_pos_iff.mp (by linarith)⟩
  -- END PROOF

end LeanLibrary.LiftIncrement
