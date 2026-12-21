module

public import LeanLibrary.ComplexDynamics.CylinderProjection.Defs

public section

namespace LeanLibrary.CylinderProjection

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

theorem regular_iff {a w : ℂ} (ha : a ≠ 0)
    (he : factor a w = factor a 0 ↔ ∃ n : ℤ, w = 0 + n/a) :
    w ∈ regularSet a ↔ ∀ n : ℤ, w ≠ n/a := by
  -- BEGIN PROOF
  have hzero : factor a 0 = 1 := by simp [factor]
  rw [hzero] at he
  change factor a w ≠ 1 ↔ _
  simp only [ne_eq, he, not_exists, zero_add]
  -- END PROOF

end LeanLibrary.CylinderProjection
