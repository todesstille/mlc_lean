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

theorem large_projection {a s w : ℂ} {δ : ℝ} (hd : 0 < δ)
    (hs : ‖s‖ ≤ 60 * ‖a‖) (hw : w ∈ regularSet a) (ht : δ ≤ ‖tau a s w‖) :
    δ * ‖factor a w - 1‖ ≤ 60 * ‖a‖ := by
  -- BEGIN PROOF
  have he := congrArg norm (tau_equation (s := s) hw)
  rw [norm_mul, norm_sub_rev (1 : ℂ) (factor a w)] at he
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (he.le.trans hs)
  -- END PROOF

end LeanLibrary.PoleAvoidance
