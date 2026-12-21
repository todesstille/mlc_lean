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

theorem log_zero {h : ℂ → ℂ} (hh : h ∈ baseClass) (z : ℂ) : paramLog h z 0 = 0 := by
  -- BEGIN PROOF
  have hs : fixedPt h 0 = 0 := by
    rw [fixedPt, turn_jet.2.1, (second_at_one hh).1]
  simp [paramLog, quotient, hs]
  -- END PROOF

end LeanLibrary.ParameterIncrement
