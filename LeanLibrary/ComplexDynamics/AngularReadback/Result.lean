module

public import LeanLibrary.ComplexDynamics.AngularReadback.Sector

/-! AngularReadback — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AngularReadback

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

open LeanLibrary.PerturbedRayWindow

open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterLevels
open LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
variable {τ α β : ℝ} {r : ℕ}

theorem uniform :
    ∀ᶠ M : ℕ in atTop, ∃ τ > (0:ℝ), ∃ N : ℕ, ∀ᶠ q : ℕ in atTop,
      ∀ e : ℂ, (e = 1 ∨ e = -1) → ∃ η : ℕ, η ≤ 1 ∧ ∀ p ≥ N, Sector q p M η τ e := by
  obtain ⟨B,K,h⟩ := ReciprocalFlight.bounds
  have hh := wide_frames (zero_lt_one.trans_le h.unit)
  filter_upwards [hh,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8:ℝ)),
    tendsto_natCast_atTop_atTop.eventually h.levels] with j hj hj' hl
  obtain ⟨l,m,C,δ,ρ,R,hρ,hρ',τ,hτ,h₀⟩ := hj
  obtain ⟨N,hN⟩ := (starts hl hj' hρ).exists
  have hj₀ : 0 < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
  refine ⟨τ,hτ,N+2*j,?_⟩
  obtain ⟨L,hL⟩ := eventually_atTop.mp (h₀.and ((OuterBridge.physical 2).and
    ((eventual_room l N C R).and (eventually_gt_atTop 0))))
  refine eventually_atTop.mpr ⟨L+1,?_⟩
  rintro (_|n) hn
  · omega
  obtain ⟨⟨Y,G,hg,hw⟩,hi,hr,hn'⟩ := hL n (by omega)
  have hs : ball (-1:ℂ) ρ ⊆ closedBall (0:ℂ) 2 := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    have ha := dist_triangle z (-1) 0
    rw [dist_zero_right,dist_zero_right,norm_neg,norm_one] at ha
    linarith [mem_ball.mp hz]
  exact fun _ he => sectors hg hN he hj₀ hn' (hi.1.mono hs) hr hw

end LeanLibrary.AngularReadback
