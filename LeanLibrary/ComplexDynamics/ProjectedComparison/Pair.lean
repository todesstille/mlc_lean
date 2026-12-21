module

public import LeanLibrary.ComplexDynamics.ProjectedComparison.Defs

public section

namespace LeanLibrary.ProjectedComparison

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
open LeanLibrary.ParameterIncrement

theorem pair_inputs {h : ℂ → ℂ} {r : ℝ} {a b : ℂ} (hp : Pair h r a b) :
    Input h a ∧ Input h b := by
  -- BEGIN PROOF
  have hr := hp.range.toSmallAngles
  have hsub : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r :=
    closedBall_subset_ball (by linarith [hr.pos])
  exact ⟨from_angles hr hp.base (hsub hp.first) hp.nonzero,
    from_angles hr hp.base (hsub hp.last) hp.other⟩
  -- END PROOF

end LeanLibrary.ProjectedComparison
