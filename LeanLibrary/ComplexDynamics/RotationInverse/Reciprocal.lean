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

theorem reciprocal_error {u v : ℂ} (he : u * v = 1) (hu : 3/4 ≤ ‖u‖) :
    ‖v + 1‖ ≤ 2 * ‖u + 1‖ := by
  -- BEGIN PROOF
  have he' : u * (v + 1) = u + 1 := by rw [mul_add, he, mul_one, add_comm]
  have hb := congrArg norm he'
  rw [norm_mul] at hb
  have hh := mul_le_mul_of_nonneg_right hu (norm_nonneg (v + 1))
  linarith [norm_nonneg (v + 1)]
  -- END PROOF

end LeanLibrary.RotationInverse
