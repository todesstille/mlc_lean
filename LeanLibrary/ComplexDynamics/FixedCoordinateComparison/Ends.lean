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

theorem opposite_heights (D E : ℝ) : ∃ t : ℝ, 0 < t ∧ D < |t| ∧ E < |t| ∧ D < |-t| ∧ E < |-t| := by
  -- BEGIN PROOF
  let t := |D| + |E| + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hd : D < t := by dsimp [t]; linarith [le_abs_self D, abs_nonneg E]
  have he : E < t := by dsimp [t]; linarith [le_abs_self E, abs_nonneg D]
  refine ⟨t, ht, ?_⟩
  rw [abs_neg, abs_of_pos ht]
  exact ⟨hd, he, hd, he⟩
  -- END PROOF

end LeanLibrary.FixedCoordinateComparison
