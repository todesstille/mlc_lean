module

public import LeanLibrary.ComplexDynamics.LiftBounds.Defs

public section

namespace LeanLibrary.LiftBounds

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

theorem prefactor_bound {h : ℂ → ℂ} {a : ℂ} (hi : Input h a) :
    ‖kappa*a/fixedPt h a‖ ≤ 540 := by
  -- BEGIN PROOF
  rw [norm_div, norm_mul]
  apply (div_le_iff₀ (norm_pos_iff.mpr (fixed_location hi).1)).mpr
  calc
    ‖kappa‖ * ‖a‖ ≤ 9 * ‖a‖ :=
      mul_le_mul_of_nonneg_right kappa_size.2.1.le (norm_nonneg a)
    _ ≤ 9 * (60 * ‖fixedPt h a‖) := mul_le_mul_of_nonneg_left hi.lower (by norm_num)
    _ = 540 * ‖fixedPt h a‖ := by ring
  -- END PROOF

end LeanLibrary.LiftBounds
