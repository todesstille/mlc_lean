module

public import LeanLibrary.ComplexDynamics.LiftBounds.Defs

public section

namespace LeanLibrary.LiftBounds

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

theorem inner_subset : inner ⊆ localDisk ∧ (0 : ℂ) ∈ inner ∧ ∀ z ∈ inner, ‖z‖ ≤ 1/2 := by
  -- BEGIN PROOF
  refine ⟨closedBall_subset_ball (by norm_num [radius]), ?_, ?_⟩
  · exact mem_closedBall_self (by norm_num [radius])
  · intro z hz
    have hnorm : ‖z‖ ≤ radius / 8 := mem_closedBall_zero_iff.mp hz
    exact hnorm.trans (by norm_num [radius])
  -- END PROOF

end LeanLibrary.LiftBounds
