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

theorem phase_chord {h : ℂ → ℂ} {a x y : ℂ} (hi : Input h a) (hx : x ∈ LeanLibrary.LiftBounds.inner) (hy : y ∈ LeanLibrary.LiftBounds.inner) :
    ‖increment h a x - increment h a y‖ ≤ cauchyBound * ‖x-y‖ := by
  -- BEGIN PROOF
  have ha := increment_analytic hi
  exact inner_lipschitz ha inner_subset.1
    (fun _ hz => derivative_bound ha (fun _ ht => increment_bounded hi ht) hz) hy hx
  -- END PROOF

end LeanLibrary.ProjectedComparison
