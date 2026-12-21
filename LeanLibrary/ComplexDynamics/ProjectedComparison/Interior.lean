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

theorem slope_inside {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f localDisk) :
    AnalyticOnNhd ℂ (dslope f 0) LeanLibrary.LiftBounds.inner := by
  -- BEGIN PROOF
  intro z hz
  exact AnalyticAt.dslope (ha z (inner_subset.1 hz)) 0
  -- END PROOF

end LeanLibrary.ProjectedComparison
