module

public import LeanLibrary.ComplexDynamics.SecondTransitChart.Result

/-! From terminal reciprocal coordinates to a moving physical point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalTimeLimit

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℝ} {a : ℕ → ℂ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

open LeanLibrary.HornReciprocal LeanLibrary.SecondTransitChart LeanLibrary.ReturningHalfPlane
open LeanLibrary.FlightSelection LeanLibrary.OrbitClockIdentity LeanLibrary.PhysicalFlightMarks
variable {c W : ℂ} {v₁ v₂ : ℕ → ℂ}

/-- Closed coefficient disk in the normalization of the horn. -/
theorem coefficient_disk (b : Run d p l C δ P Q) (hC : 0 < C) :
    ‖2*(limitCoeff/criticalValue) - 5‖ ≤ 2 := by
  have hh := ((scale_limit b hC).div_const criticalValue).const_mul 2
  apply le_of_tendsto ((hh.sub_const 5).norm)
  filter_upwards [b.data,b.member] with i hi hu
  have hb := LeanLibrary.RepellingFatou.disk_coeff
    (hi.motion.normal.normal _ hu).based.base
  simp only [HornReciprocal.scale,mul_div_cancel_right₀ _ cv_ne]
  exact hb

theorem side (hc : ‖2*(limitCoeff/criticalValue) - 5‖ ≤ 2)
    (hd : 0 < D) (hw : ‖w+D‖ ≤ D/2) : (time w).re < 0 := by
  let A := limitCoeff/criticalValue
  have h₁ := (abs_le.mp ((Complex.abs_re_le_norm _).trans hc)).1
  have h₂ := abs_le.mp ((Complex.abs_im_le_norm _).trans hc)
  have h₃ := (abs_le.mp ((Complex.abs_re_le_norm _).trans hw)).2
  have h₄ := abs_le.mp ((Complex.abs_im_le_norm _).trans hw)
  norm_num [Complex.mul_re,Complex.mul_im] at h₁ h₂ h₃ h₄
  have hl : (A*w).re < 0 := by
    change (limitCoeff/criticalValue*w).re < 0
    rw [Complex.mul_re]
    nlinarith [mul_le_mul_of_nonneg_left h₃
        (by linarith : 0 ≤ (limitCoeff/criticalValue).re),
      mul_nonneg (show 0 ≤ (limitCoeff/criticalValue).im+1 by linarith)
        (show 0 ≤ w.im+D/2 by linarith),
      mul_nonneg (show 0 ≤ 1-(limitCoeff/criticalValue).im by linarith)
        (show 0 ≤ D/2-w.im by linarith)]
  have he : limitCoeff*w = criticalValue*(A*w) := by
    unfold A
    field_simp [cv_ne]
  have hp : 0 < (limitCoeff*w).re := by
    rw [he,mul_re]
    rw [mul_re] at hl
    norm_num [criticalValue]
    linarith
  have hn : limitCoeff*w ≠ 0 := fun h => by rw [h,zero_re] at hp;exact lt_irrefl _ hp
  rw [time,invertAt,neg_re,inv_re]
  exact neg_lt_zero.mpr (div_pos hp (Complex.normSq_pos.mpr hn))

end LeanLibrary.TerminalTimeLimit
