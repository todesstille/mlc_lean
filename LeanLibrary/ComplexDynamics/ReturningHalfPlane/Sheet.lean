module

public import LeanLibrary.ComplexDynamics.ReturningHalfPlane.Terminal

/-! ReturningHalfPlane — Sheet. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturningHalfPlane

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.NearParabolicFamily LeanLibrary.ParabolicInfinity
open LeanLibrary.QuantitativeInverse
variable {f : ℂ → ℂ} {z : ℂ}

open LeanLibrary.InfinityJet

open LeanLibrary.LogarithmicRotation LeanLibrary.TurnQuotient
open LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow LeanLibrary.SymmetricDrift
variable {a s y : ℂ}

open LeanLibrary.ReciprocalFlight LeanLibrary.RepellingFatou
open LeanLibrary.FlightSelection LeanLibrary.MovingFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.InouShishikuraDomain LeanLibrary.RootPetal
variable {e u : ℂ} {n N : ℕ} {ρ : ℝ} {G : ℂ → ℂ → ℂ} {Y : ℂ → ℝ → ℂ} {X : ℂ → ℂ}

/-- Choose one branch with real part strictly between one and two. -/
def sheet (z : ℂ) := 1 + 1/2 + Complex.log (-z)/kappa

theorem regular_sheet (hz : z.re < 0) : AnalyticAt ℂ sheet z := by
  have ha : -z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hz]))
  exact analyticAt_const.add ((analyticAt_id.neg.clog ha).div_const (c := kappa))

theorem read_sheet (hz : z.re < 0) :
    1 < (sheet z).re ∧ (sheet z).re < 2 ∧ turn (sheet z) = z := by
  have hh : 0 < (-z).re := by simp [hz]
  have hb : -z ≠ 0 := by intro h; rw [h] at hh; simp at hh
  have hp := Real.pi_pos
  have hk : kappa ≠ 0 := by unfold kappa; exact mul_ne_zero (mul_ne_zero
    (by norm_num) (Complex.ofReal_ne_zero.mpr hp.ne')) Complex.I_ne_zero
  have he : (Complex.log (-z)/kappa).re = (-z).arg/(2*Real.pi) := by
    rw [kappa,← div_div,Complex.div_I]
    simp [Complex.div_im,Complex.log_im]
    field_simp
  have ht := Complex.neg_pi_lt_arg (-z)
  have hl := Complex.arg_lt_pi_iff.mpr (Or.inl hh.le)
  have ha : (sheet z).re = 1+1/2+(-z).arg/(2*Real.pi) := by
    rw [sheet,Complex.add_re,he]
    norm_num
  have h₀ : 0 < 2*Real.pi := by positivity
  refine ⟨?_,?_,?_⟩
  · linarith [(lt_div_iff₀ h₀).mpr (show -(1/2)*(2*Real.pi) < (-z).arg by linarith)]
  · linarith [(div_lt_iff₀ h₀).mpr (show (-z).arg < 1/2*(2*Real.pi) by linarith)]
  rw [sheet,turn,mul_add,mul_div_cancel₀ _ hk,Complex.exp_add,Complex.exp_log hb]
  rw [show kappa*(1+1/2) = 2*Real.pi*Complex.I+Real.pi*Complex.I by unfold kappa; ring,
    Complex.exp_add,Complex.exp_two_pi_mul_I,Complex.exp_pi_mul_I]
  ring

end LeanLibrary.ReturningHalfPlane
