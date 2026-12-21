module

public import LeanLibrary.ComplexDynamics.TransitBounds.Result

/-! Arbitrarily small relative error in the reciprocal phase. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseAccuracy

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.AnalyticMotion

variable {J m : ℕ} {T : ℝ}

/-- The linear error can be taken arbitrarily small at the price of
a fixed larger constant. -/
def allowance (ε : ℝ) :=
  10^12 * (|Real.log (10^12 / ε)| + 2*Real.pi + 1) + ε

theorem log_slack (hp : 0 < ε) (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) :
    10^12 * ‖Complex.log z - Complex.log w‖ ≤ ε*‖z-w‖ + allowance ε := by
  have hz' : 0 < ‖z‖ := by linarith
  have hw' : 0 < ‖w‖ := by linarith
  have hd : 0 ≤ ‖z-w‖ := norm_nonneg _
  have hx : |Real.log ‖z‖ - Real.log ‖w‖| ≤ Real.log (1+‖z-w‖) := by
    rw [abs_le]
    constructor
    · rw [neg_le,neg_sub,← Real.log_div hw'.ne' hz'.ne']
      apply Real.log_le_log (div_pos hw' hz')
      rw [div_le_iff₀ hz']
      nlinarith [norm_sub_norm_le w z,norm_sub_rev w z]
    · rw [← Real.log_div hz'.ne' hw'.ne']
      apply Real.log_le_log (div_pos hz' hw')
      rw [div_le_iff₀ hw']
      nlinarith [norm_sub_norm_le z w]
  have h := norm_le_abs_re_add_abs_im (Complex.log z - Complex.log w)
  rw [sub_re,sub_im,Complex.log_re,Complex.log_re,Complex.log_im,Complex.log_im] at h
  have hi : |z.arg-w.arg| ≤ 2*Real.pi := abs_le.mpr
    ⟨by linarith [neg_pi_lt_arg z,arg_le_pi w],by linarith [arg_le_pi z,neg_pi_lt_arg w]⟩
  have he := Real.log_le_sub_one_of_pos
    (div_pos (by linarith : 0 < 1+‖z-w‖) (by positivity : 0 < 10^12 / ε))
  rw [Real.log_div (by positivity) (by positivity),
    show (1+‖z-w‖)/(10^12/ε) = (ε+ε*‖z-w‖)/10^12 by field_simp] at he
  unfold allowance
  linarith [le_abs_self (Real.log (10^12/ε))]

theorem repair (hp : 0 < ε) (hb : ‖b‖ ≤ 10^12) (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖)
    (hz' : 1 ≤ ‖a⁻¹-z‖) (hw' : 1 ≤ ‖a⁻¹-w‖) :
    ‖time b a z - time b a w - (z-w)‖ ≤ 2*ε*‖z-w‖ + 2*allowance ε := by
  have h := log_slack hp hz' hw'
  rw [show (a⁻¹-z)-(a⁻¹-w) = w-z by ring,norm_sub_rev w z] at h
  rw [show time b a z - time b a w - (z-w) = -b * ((Complex.log z - Complex.log w) +
    (Complex.log (a⁻¹-z) - Complex.log (a⁻¹-w))) by unfold time;ring,norm_mul,norm_neg]
  refine (mul_le_mul hb (norm_add_le _ _) (norm_nonneg _) (by positivity)).trans ?_
  linarith [log_slack hp hz hw]

end LeanLibrary.PhaseAccuracy
