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

theorem near_period {a w : ℂ} {δ : ℝ} {n : ℤ} (ha : a ≠ 0) (hd : 0 < δ)
    (hf : δ * ‖factor a w - 1‖ ≤ 60 * ‖a‖)
    (hc : ‖a‖ * ‖w - (n : ℂ)/a‖ ≤ ‖factor a w - 1‖) :
    ‖w - (n : ℂ)/a‖ < exclusion δ := by
  -- BEGIN PROOF
  have hscaled : ‖a‖ * (‖w - (n : ℂ) / a‖ * δ) ≤ ‖a‖ * 60 := by
    calc
      ‖a‖ * (‖w - (n : ℂ) / a‖ * δ) = δ * (‖a‖ * ‖w - (n : ℂ) / a‖) := by ring
      _ ≤ δ * ‖factor a w - 1‖ := mul_le_mul_of_nonneg_left hc hd.le
      _ ≤ ‖a‖ * 60 := by simpa only [mul_comm (60 : ℝ)] using hf
  have hcancel := (mul_le_mul_iff_right₀ (norm_pos_iff.mpr ha)).mp hscaled
  exact (lt_div_iff₀ hd).mpr (hcancel.trans_lt (by norm_num))
  -- END PROOF

end LeanLibrary.PoleAvoidance
