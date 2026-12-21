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

theorem derivative_ends {b d z s : ℂ} (hb : ‖b‖ ≤ cauchyBound) (hd : ‖d‖ ≤ 540)
    (hz : ‖z‖ ≤ 1/2) (hs : ‖s‖ ≤ 1/2) :
    ‖b * (d*z*(s-z))‖ ≤ endBound * ‖z‖ ∧
    ‖b * (d*z*(s-z))‖ ≤ endBound * ‖z-s‖ := by
  -- BEGIN PROOF
  have hsz : ‖s - z‖ ≤ 1 := (norm_sub_le s z).trans (by linarith)
  have hz₁ : ‖z‖ ≤ 1 := by linarith
  have hbd : ‖b‖ * ‖d‖ ≤ endBound := by
    calc
      ‖b‖ * ‖d‖ ≤ cauchyBound * 540 :=
        mul_le_mul hb hd (norm_nonneg d) (by norm_num [cauchyBound])
      _ ≤ endBound := by norm_num [endBound, cauchyBound]
  have hprod : ‖b * (d * z * (s - z))‖ = ‖b‖ * ‖d‖ * ‖z‖ * ‖s - z‖ := by
    simp only [norm_mul, mul_assoc]
  rw [hprod]
  constructor
  · have h := mul_le_mul_of_nonneg_left hsz
      (mul_nonneg (mul_nonneg (norm_nonneg b) (norm_nonneg d)) (norm_nonneg z))
    exact (by simpa only [mul_one] using h : _ ≤ ‖b‖ * ‖d‖ * ‖z‖).trans
      (mul_le_mul_of_nonneg_right hbd (norm_nonneg z))
  · have h := mul_le_mul_of_nonneg_left hz₁ (mul_nonneg (norm_nonneg b) (norm_nonneg d))
    rw [norm_sub_rev z s]
    exact mul_le_mul_of_nonneg_right
      ((by simpa only [mul_one] using h : _ ≤ ‖b‖ * ‖d‖).trans hbd) (norm_nonneg _)
  -- END PROOF

end LeanLibrary.LiftBounds
