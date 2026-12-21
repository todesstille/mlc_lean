module

public import LeanLibrary.ComplexDynamics.SatelliteReadback.Recover

/-! SatelliteReadback — Single. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteReadback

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

open LeanLibrary.ReciprocalFlight LeanLibrary.QuantitativeInverse LeanLibrary.ParabolicInfinity
open LeanLibrary.InfinityJet LeanLibrary.NearParabolicFamily

/-- Only one endpoint is moved. Neither periodicity nor compatibility
at adjacent return times is imposed on the new endpoint. -/
theorem one_mark {X H : ℂ → ℂ} {U : ℂ → ℝ → ℂ} {J : Set ℝ} {a₁ a₂ : ℝ}
    (h₀ : Marks K D ρ J a₁ a₂ G X U) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (ha : AnalyticOnNhd ℂ H (ball 0 ρ))
    (hf : ∀ a ∈ ball (0:ℂ) ρ, 4*K * ‖transit (G a) (H a) + D‖ ≤ D) :
    Estimate D {t} (equation G X (fun a _ => H a) e k) := by
  have hd : 0 < D := by linarith [b.large]
  refine ⟨hd,?_,fun _ _ => continuousOn_const,?_⟩
  · intro _ _ s hs
    let a := detune e k s
    have hu : a ∈ ball (0:ℂ) ρ := b.offset he hk hs
    have hh : AnalyticAt ℂ (uncurry G) (a,0) :=
      h₀.regular _ ⟨hu,mem_ball_self (by linarith [radius_pos])⟩
    have hc : ∀ᶠ u in 𝓝 a, G u ∈ baseClass := by
      filter_upwards [isOpen_ball.mem_nhds hu] with u hu using h₀.base u hu
    have ho := (h₀.passage b he hk hs h₀.lo).1
    have hx := reciprocal hh hc (h₀.orbit hu (k := k) fun i hi => (ho i hi.le).2)
      (ho k le_rfl).1
    have hn : H a ≠ 0 := by
      intro hz
      have hy := hf a hu
      have hK := b.level.toBounds.unit
      rw [hz,show transit (G a) 0 = 0 by simp [transit,invertAt],zero_add,
        Complex.norm_real,Real.norm_of_nonneg hd.le] at hy
      nlinarith
    have hy := reciprocal hh hc (ha _ hu) hn
    have hp := (turn_jet.1 a trivial).pow k
    exact ((hp.mul hx).sub (hp.mul hy)).comp (f := detune e k) (FlightSelection.regular hd hs k e)
  intro _ _ s hs
  have hu := b.offset he hk hs
  have hw := (b.time k hk).window b.level he (disc_iff.mp hs)
  exact (shoot b.level (b.time k hk) hw (h₀.base _ hu) (h₀.x _ hu) (hf _ hu)).2

end LeanLibrary.SatelliteReadback
