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

theorem horizontal_valid {δ D a : ℝ} {w : ℂ} (hi : Input Qzero a) (hd : 0 < δ)
    (hs : δ ≤ radius/4) (ha : ‖(a : ℂ)‖ ≤ δ/240)
    (hw : w ∈ theta a D) (he : w ∈ theta a (exclusion δ)) : Valid D a w := by
  -- BEGIN PROOF
  obtain ⟨hr, ht⟩ := projection_small hi.nonzero hd ha hi.upper he
  have ht' := ht.trans_le hs
  have hunit : radius / 4 < 1 := by norm_num [radius]
  refine ⟨hw, ⟨hr, ?_⟩, ht'.trans hunit⟩
  change tau (a : ℂ) (fixedPt Qzero (a : ℂ)) w ∈ localDisk
  simpa only [localDisk, mem_ball, dist_zero_right] using ht'
  -- END PROOF

end LeanLibrary.FixedCoordinateComparison
