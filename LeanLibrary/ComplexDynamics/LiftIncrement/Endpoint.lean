module

public import LeanLibrary.ComplexDynamics.LiftIncrement.Defs

public section

namespace LeanLibrary.LiftIncrement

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

theorem fixed_location {h : ℂ → ℂ} {a : ℂ} (hi : Input h a) :
    fixedPt h a ≠ 0 ∧ fixedPt h a ∈ localDisk := by
  -- BEGIN PROOF
  refine ⟨?_, (size hi.base hi.window_mem).1⟩
  intro he
  have hb := hi.lower
  rw [he, norm_zero, mul_zero] at hb
  exact hi.nonzero (norm_le_zero_iff.mp hb)
  -- END PROOF

end LeanLibrary.LiftIncrement
