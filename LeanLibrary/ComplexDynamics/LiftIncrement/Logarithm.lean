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

theorem increment_size {h : ℂ → ℂ} {a z : ℂ} (hi : Input h a)
    (hb : ‖quotient h a z - 1‖ ≤ 32 * ‖fixedPt h a‖)
    (hq : ‖quotient h a z - 1‖ < 1/2) :
    ‖increment h a z‖ ≤ 1920 := by
  -- BEGIN PROOF
  have hl := logarithm_bound hq kappa_size.1
  unfold increment
  rw [← div_div, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hi.nonzero)).mpr
  linarith [hi.upper]
  -- END PROOF

end LeanLibrary.LiftIncrement
