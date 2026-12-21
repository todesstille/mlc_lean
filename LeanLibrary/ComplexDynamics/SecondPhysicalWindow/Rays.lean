module

public import LeanLibrary.ComplexDynamics.SatelliteResidue.Result

/-! Exact time and Green heights in second-level physical coordinates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondPhysicalWindow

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

/-- Actual second-level coordinate, in terms of the first logarithmic
rotation. The sign is a multiplier sign in this chart. -/
def point (q p : ℕ) (e z : ℂ) := plane q (e / ((p:ℂ)-z))

def sections (q p η : ℕ) (e : ℂ) (A : ℝ) :=
  ∀ b' ∈ Icc (1:ℝ) (2^q), ∃ z : ℂ, ‖z‖ ≤ A ∧
    parameterRay (direction (2^η*firstAngle q)) (2^η * b' / 2^((p+3)*q)) = point q p e z

theorem rays :
    ∃ A > (0:ℝ), ∃ N : ℕ, ∀ᶠ q : ℕ in atTop, ∀ e : ℂ, (e = 1 ∨ e = -1) →
    ∃ η : ℕ, η ≤ 1 ∧ ∀ p ≥ N, sections q p η e A := by
  obtain ⟨B,K,h⟩ := ReciprocalFlight.bounds
  have hh := frames (zero_lt_one.trans_le h.unit)
  obtain ⟨j,hj,hj',hl⟩ := (hh.and ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8:ℝ))).and (tendsto_natCast_atTop_atTop.eventually h.levels))).exists
  obtain ⟨l,m,C,δ,ρ,R,hρ,hρ',h₀⟩ := hj
  obtain ⟨N,hN⟩ := (starts hl hj' hρ).exists
  have hj₀ : 0 < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
  refine ⟨j/1024,by positivity,N+2*j,?_⟩
  obtain ⟨L,hL⟩ := eventually_atTop.mp (h₀.and ((OuterBridge.physical 2).and
    ((eventual_room l N C R).and (eventually_gt_atTop 0))))
  refine eventually_atTop.mpr ⟨L+1,?_⟩
  rintro (_|n) hn
  · omega
  obtain ⟨⟨Y,G,hg⟩,hi,hr,hn'⟩ := hL n (by omega)
  have hs : ball (-1:ℂ) ρ ⊆ closedBall (0:ℂ) 2 := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    have ha := dist_triangle z (-1) 0
    rw [dist_zero_right,dist_zero_right,norm_neg,norm_one] at ha
    linarith [mem_ball.mp hz]
  intro e he
  obtain ⟨η,hη,ha⟩ := SatelliteResidue.synchronized hg hN he rfl hj₀ hn' (hi.1.mono hs) hr
  refine ⟨η,hη,?_⟩
  intro p hp
  obtain ⟨r,rfl⟩ : ∃ r, p = N+r+2*j := ⟨p-N-2*j,by omega⟩
  simpa only [sections,label,id_eq,Int.cast_one,one_mul,← angle_power,angleAfter,point] using ha r

end LeanLibrary.SecondPhysicalWindow
