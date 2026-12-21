module

public import LeanLibrary.ComplexDynamics.LiftDrift.Logarithms

/-! The corrected time increment has a summable quadratic error. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftDrift

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {b v : ℂ}

theorem precision_large : 4 ≤ precision := by norm_num [precision]

theorem drift_bound (hb : ‖b‖ ≤ 10^12) (hw : precision ≤ ‖w‖) (hw' : precision ≤ ‖w-a⁻¹‖) :
    ‖drift b a w‖ ≤ 1 := by
  have he (z : ℂ) (hz : precision ≤ ‖z‖) : ‖b/z‖ ≤ 1/2 := by
    have hp := precision_large.trans hz
    rw [norm_div,div_le_iff₀ (by linarith : 0 < ‖z‖)]
    unfold precision at hz
    linarith
  exact (norm_add_le _ _).trans (by linarith [he _ hw,he _ hw'])

theorem drift_square (hb : ‖b‖ ≤ 10^12) (a w : ℂ) :
    ‖drift b a w‖^2 ≤ 2*10^24*rate a w := by
  have he := norm_add_le (b/w) (b/(w-a⁻¹))
  rw [norm_div,norm_div,div_eq_mul_inv,div_eq_mul_inv] at he
  have hu : ‖drift b a w‖ ≤ 10^12*‖w‖⁻¹ + 10^12*‖w-a⁻¹‖⁻¹ :=
    he.trans (add_le_add (mul_le_mul_of_nonneg_right hb (by positivity))
      (mul_le_mul_of_nonneg_right hb (by positivity)))
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  unfold rate
  linarith [sq_nonneg (‖w‖⁻¹-‖w-a⁻¹‖⁻¹),norm_nonneg a]

def timeBound : ℝ := 10^27

theorem time_step (hi : Input h a) (hc : corridor a w) (hu : precision*‖a‖ ≤ 1)
    (hw : precision ≤ ‖w‖) (hw' : precision ≤ ‖w-a⁻¹‖)
    (hs : clear w) (hs' : clear (a⁻¹-w)) (he : ‖error (liftMap h a) w‖ ≤ 1/4) :
    ‖time (coefficient h a) a (liftMap h a w) - time (coefficient h a) a w - 1‖ ≤
      timeBound*rate a w := by
  let b := coefficient h a
  let g := error (liftMap h a) w
  let d := drift b a w
  have hb : ‖b‖ ≤ 10^12 := coefficient_bound hi
  have hv : ‖1+g‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; change ‖g‖ ≤ 1/4 at he; linarith)
  have ht := time_local hs hs' (precision_large.trans hw) (precision_large.trans hw') hv b
  rw [show w+(1+g) = liftMap h a w by unfold g error; ring] at ht
  have h₁ : ‖g-d‖ ≤ pairBound*rate a w := two_poles hi hc hu hw hw'
  have h₂ : ‖d‖^2 ≤ 2*10^24*rate a w := drift_square hb _ _
  have h₃ : ‖d*g‖ ≤ ‖g-d‖ + ‖d‖^2 := by
    rw [norm_mul]
    have hn : ‖d‖ ≤ 1 := drift_bound hb hw hw'
    nlinarith [mul_le_mul_of_nonneg_left (norm_sub_norm_le g d) (norm_nonneg d),
      mul_le_mul_of_nonneg_right hn (norm_nonneg (g-d))]
  have hf : ‖1+g-d*(1+g)-1‖ ≤ 2*‖g-d‖ + ‖d‖^2 := by
    rw [show 1+g-d*(1+g)-1 = g-d-d*g by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have hs₁ := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ 8*(‖w‖⁻¹)^2 + 8*(‖w-a⁻¹‖⁻¹)^2 by positivity)
  have hl := norm_sub_le (time b a (liftMap h a w) - time b a w - (1+g-d*(1+g))) (-(1+g-d*(1+g)-1))
  rw [norm_neg,show time b a (liftMap h a w) - time b a w - (1+g-d*(1+g)) - -(1+g-d*(1+g)-1) =
    time b a (liftMap h a w) - time b a w - 1 by ring] at hl
  refine hl.trans ?_
  change ‖_ - (1+g-d*(1+g))‖ ≤ _ at ht
  unfold timeBound rate
  unfold pairBound remainderBound rate at h₁
  unfold rate at h₂
  linarith [norm_nonneg a,sq_nonneg (‖w‖⁻¹),sq_nonneg (‖w-a⁻¹‖⁻¹)]

end LeanLibrary.LiftDrift
