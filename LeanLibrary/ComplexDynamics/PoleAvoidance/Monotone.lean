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

theorem theta_mono {a : ℂ} {D E : ℝ} (h : D ≤ E) : theta a E ⊆ theta a D := by
  -- BEGIN PROOF
  exact interior_mono (compl_subset_compl.mpr (iUnion_mono fun _ => ball_subset_ball h))
  -- END PROOF

end LeanLibrary.PoleAvoidance
