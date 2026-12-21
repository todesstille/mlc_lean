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

theorem pick_angle {r R δ : ℝ} (hr : 0 < r) (hR : 0 < R) (hd : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ b < R ∧ b < r ∧ b ≤ δ/240 := by
  -- BEGIN PROOF
  let m := min R (min r (δ / 240))
  have hm : 0 < m := lt_min hR (lt_min hr (by positivity))
  have hlt : m / 2 < m := by linarith
  have hR' : m ≤ R := min_le_left _ _
  have hr' : m ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hd' : m ≤ δ / 240 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨m / 2, by positivity, hlt.trans_le hR', hlt.trans_le hr', hlt.le.trans hd'⟩
  -- END PROOF

end LeanLibrary.FixedCoordinateComparison
