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

theorem parameter_branch {h : ℂ → ℂ} {z a : ℂ} (hh : h ∈ baseClass) (ha : turn a ∈ window)
    (hz : z ∈ localDisk) :
    1 + z * cofactor h (turn a) z ≠ 0 ∧ quotient h a z ∈ Complex.slitPlane := by
  -- BEGIN PROOF
  have hu := (factor_data hh ha).bound z hz
  have hd := denom_bound hz hu
  have hs : fixedPt h a ∈ localDisk := (size hh ha).1
  have hq : ‖quotient h a z - 1‖ ≤ 32 * ‖fixedPt h a‖ :=
    quotient_size hd.1 hu
  exact ⟨hd.2, (branch_disk hs hq).2.1⟩
  -- END PROOF

end LeanLibrary.ParameterIncrement
