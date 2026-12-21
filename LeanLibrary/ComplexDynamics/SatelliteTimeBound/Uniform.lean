module

public import LeanLibrary.ComplexDynamics.OrbitClockIdentity.Result

/-! A physical lower time estimate on every bounded translated second phase. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteTimeBound

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.RootPetal LeanLibrary.HyperbolicComponents
open LeanLibrary.LavaursFibers LeanLibrary.ReturningHalfPlane
variable {S : Set ℂ} {c f g : ℂ → ℂ}

open LeanLibrary.OrbitClockIdentity

open LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily LeanLibrary.CriticalShot
open LeanLibrary.FlightClock LeanLibrary.TurnQuotient
variable {s z : ℂ} {F : ℕ → ℝ → ℂ → ℂ}

/-- Only compactness of the first physical sheet is needed.
The coefficient in the time estimate will come from the calibration. -/
theorem uniform :
    ∀ᶠ n : ℕ in atTop, ∀ {l C δ Y G}, Data n l C δ Y G →
      ∀ u ∈ ball (-1:ℂ) δ, ∀ z : ℂ, 1 < z.re → z.re < 2 →
        potential (plane n u) (row n Y u z) ≤ 2^(n+1) := by
  let L : ℂ × ℂ → ℂ × ℂ := fun p => (param p.1,affine p.1 p.2)
  have hc : Continuous L := by
    unfold L param affine scale turn CardioidPortrait.cardioidParam
    fun_prop
  have hh := continuous_green_pair.comp hc
  obtain ⟨A,hA⟩ := ((isCompact_closedBall (0:ℂ) 1).prod
    (isCompact_closedBall (0:ℂ) (1/5))).exists_bound_of_continuousOn hh.continuousOn
  filter_upwards [PhaseTargets.angle_small 2 one_pos,
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
      (eventually_ge_atTop A)] with n hn hm
  intro l C δ Y G d u hu z hz hz'
  have ha := (hn u (input_angle hu d.size n).1).1
  have he : z ≠ 1 := by rintro rfl; simp at hz
  have hr := (d.panel hu).clear.room
  have hb := ((d.panel hu).clear.slit z ⟨hz.le,by linarith⟩ hz'.le he).2
  have hd := hA (angle n u,Y u z)
    ⟨ball_subset_closedBall ha,ball_subset_closedBall hb⟩
  rw [Real.norm_eq_abs] at hd
  exact ((le_abs_self _).trans hd).trans
    (hm.trans (pow_le_pow_right₀ (by norm_num) (by omega)))

end LeanLibrary.SatelliteTimeBound
