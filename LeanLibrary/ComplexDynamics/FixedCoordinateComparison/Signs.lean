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

theorem height_signs {a t : ℝ} (ha : 0 < a) {w : ℂ} (hw : w.im = t) :
    (0 < (a * w).im ↔ 0 < t) ∧ ((a * w).im < 0 ↔ t < 0) := by
  -- BEGIN PROOF
  have he : ((a : ℂ) * w).im = a*t := by simp [Complex.mul_im, hw]
  rw [he]
  exact ⟨⟨fun h => pos_of_mul_pos_right h ha.le, mul_pos ha⟩,
    ⟨fun h => neg_of_mul_neg_right h ha.le, mul_neg_of_pos_of_neg ha⟩⟩
  -- END PROOF

end LeanLibrary.FixedCoordinateComparison
