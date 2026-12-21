module

public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Defs

public section

namespace LeanLibrary.FixedCoordinateComparison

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
open LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance
open LeanLibrary.LiftBounds
open LeanLibrary.QuadraticDisplacement
open LeanLibrary.PeriodDrift

theorem comparison_weights {a b C L p : ℝ} (ha : a < b) (hc : 0 < C) (hp : p < 1)
    (hl : C * (b-a) < L) :
    C * ‖(a : ℂ) - b‖ < L ∧ C * ‖(a : ℂ) - b‖ * p < L := by
  -- BEGIN PROOF
  have hnorm : ‖(a : ℂ) - b‖ = b - a := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr ha)]
    ring
  rw [hnorm]
  refine ⟨hl, ?_⟩
  have hpos : 0 < C * (b - a) := mul_pos hc (sub_pos.mpr ha)
  calc
    C * (b - a) * p < C * (b - a) * 1 := mul_lt_mul_of_pos_left hp hpos
    _ = C * (b - a) := mul_one _
    _ < L := hl
  -- END PROOF

end LeanLibrary.FixedCoordinateComparison
