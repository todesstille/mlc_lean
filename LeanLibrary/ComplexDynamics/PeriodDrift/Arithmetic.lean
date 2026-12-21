module

public import LeanLibrary.ComplexDynamics.PeriodDrift.Defs

public section

namespace LeanLibrary.PeriodDrift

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

theorem nearby_gap {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    0 < nearby b n ∧ nearby b n < b ∧ b - nearby b n = b / (2 * n + 1) := by
  -- BEGIN PROOF
  have hd : (0 : ℝ) < 2 * n + 1 := by positivity
  have he : b - nearby b n = b / (2 * n + 1) := by
    unfold nearby
    field_simp [hd.ne']
    ring
  have hp : (0 : ℝ) < b / (2 * n + 1) := div_pos hb hd
  refine ⟨?_, by linarith, he⟩
  unfold nearby
  positivity
  -- END PROOF

end LeanLibrary.PeriodDrift
