module

public import LeanLibrary.ComplexDynamics.PoleAvoidance.Defs

public section

namespace LeanLibrary.PoleAvoidance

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

theorem theta_distance {a w : ℂ} {D : ℝ} (hw : w ∈ theta a D) (n : ℤ) :
    D ≤ ‖w - (n : ℂ)/a‖ := by
  -- BEGIN PROOF
  have hnot : w ∉ ⋃ j : ℤ, ball ((j : ℂ) / a) D := interior_subset hw
  apply le_of_not_gt
  intro hlt
  exact hnot (mem_iUnion.mpr ⟨n, mem_ball.mpr (by simpa only [dist_eq_norm] using hlt)⟩)
  -- END PROOF

end LeanLibrary.PoleAvoidance
