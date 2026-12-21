module

public import LeanLibrary.ComplexDynamics.ParameterIncrement.Defs

public section

namespace LeanLibrary.ParameterIncrement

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

theorem fixed_analytic {r : ℝ} (hr : SmallAngles r) {h : ℂ → ℂ} (hh : h ∈ baseClass)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) r) : AnalyticAt ℂ (fixedPt h) a := by
  -- BEGIN PROOF
  exact (sigma_analytic hh (turn a) (hr.range ha)).comp_of_eq
    (turn_jet.1 a (mem_univ a)) rfl
  -- END PROOF

end LeanLibrary.ParameterIncrement
