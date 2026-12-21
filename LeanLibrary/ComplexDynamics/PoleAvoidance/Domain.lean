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

theorem theta_domain {a : ℂ} {h : ℂ → ℂ} {δ : ℝ} (hb : δ ≤ radius/4)
    (hs : ∀ w ∈ theta a (exclusion δ), w ∈ regularSet a ∧ ‖tau a (fixedPt h a) w‖ < δ) :
    theta a (exclusion δ) ⊆ liftDomain h a := by
  -- BEGIN PROOF
  intro w hw
  obtain ⟨hr, ht⟩ := hs w hw
  exact ⟨hr, mem_ball_zero_iff.mpr (ht.trans_le hb)⟩
  -- END PROOF

end LeanLibrary.PoleAvoidance
