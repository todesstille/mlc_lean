module

public import LeanLibrary.ComplexDynamics.PerturbedRayWindow.Deviation

/-! PerturbedRayWindow — Buffer. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PerturbedRayWindow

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

open LeanLibrary.SatelliteTimeBound
variable {x w y : ℂ}

open LeanLibrary.ForwardSatelliteTime

open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections LeanLibrary.PrimaryRayPeriod
open LeanLibrary.UnitFractionOrbit LeanLibrary.RayDescent LeanLibrary.SuccessiveCharts
open LeanLibrary.TunedRayProximity LeanLibrary.PeriodicParameterPair
variable {i j q d η : ℕ} {a : ℝ}

open LeanLibrary.FiniteRayCuts LeanLibrary.CharacteristicGap

open LeanLibrary.SatelliteResidue

open LeanLibrary.PrimaryFlightWindow

open LeanLibrary.SecondPhysicalWindow

open LeanLibrary.SatelliteReadback

open LeanLibrary.BottcherWindow LeanLibrary.OppositeDepths LeanLibrary.TransitWindow
open LeanLibrary.SmallAngularAccess LeanLibrary.CuspChart
variable {T : Set ℂ} {ε θ : ℝ}

/-- The extra adjacent height window keeps the chart away from its
critical-height boundary, uniformly in the multiplier parameter. -/
theorem buffer (hb : LeanLibrary.PeriodicWindow.segment (j+1+2) 1 1 1 T n u)
    (ht : t ∈ interval n (startHeight n j)) :
    potential (plane n u) 0 < t/2 ∧ t ≤ 1 := by
  have hp := pos_factor n (j+3)
  have he : factor n (j+1+2+1) = factor n (j+3)*2^(n+1) := by
    unfold factor
    rw [← pow_add];congr 1
  have hh : (2:ℝ) ≤ 2^(n+1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n+1 by omega)
  have hd : (2:ℝ)^(n+1) ≤ factor n (j+3) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
  constructor
  · apply lt_of_lt_of_le (b := startHeight n j/2) _ (by linarith [ht.1])
    refine (hb _ ?_ ?_).1
    · rw [he,startHeight]
      field_simp
      linarith
    rw [show j+1+2 = j+3 by omega,startHeight]
    field_simp
    norm_num
  apply ht.2.trans
  rw [startHeight,← div_eq_mul_inv]
  exact (div_le_one hp).mpr hd

theorem tolerance (hε : 0 < ε) :
    ∃ τ > (0:ℝ), ∀ t > (0:ℝ), ∀ θ : ℝ, |θ| ≤ τ*t →
      |θ| * (2*Real.pi) < t/2 ∧ (16*Real.exp 2*(2*Real.pi))*|θ/t| ≤ ε := by
  let L := 16*Real.exp 2*(2*Real.pi)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨min (1/(8*Real.pi)) (ε/L),by positivity,?_⟩
  intro t ht θ hθ
  constructor
  · have hh := hθ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le)
    have hpi := Real.pi_pos
    field_simp at hh
    linarith
  rw [abs_div,abs_of_pos ht,mul_comm]
  exact (le_div_iff₀ hL).mp ((div_le_iff₀ ht).mpr
    (hθ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le)))

end LeanLibrary.PerturbedRayWindow
