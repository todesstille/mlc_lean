module

public import LeanLibrary.ComplexDynamics.TunedParentChoice.Signs

/-! TunedParentChoice — Cone. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TunedParentChoice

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

open LeanLibrary.AngularReadback

open LeanLibrary.Tuning LeanLibrary.ExteriorSector LeanLibrary.SharpSecondCap
variable {σ b' : ℝ} {p : ℕ}

open LeanLibrary.TunedHeightExclusion

open LeanLibrary.SecondPhaseCut LeanLibrary.SecondAccessCap
variable {x : ℂ} {X : ℝ} {A L : ℕ}

def Near (q m : ℕ) (X : ℝ) (e : ℂ) :=
  ∀ t ∈ Icc ((1:ℝ)/2^(q*m)) (top q m), ∀ y : ℝ, |y-X| ≤ 2*t →
    SecondPhaseCut.scaled q m e (parameterRay (direction y) t) ≤ m

theorem near :
    ∃ N : ℕ, ∀ q ≥ N, ∀ m ≥ N, ∀ X ∈ ({firstAngle q,2*firstAngle q} : Set ℝ),
      ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ Near q m X e := by
  obtain ⟨C,_,N,hN⟩ := cone_bound 1 one_pos
  obtain ⟨K,hK⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop C))
  refine ⟨N+K,fun q hq m hm X hX => ?_⟩
  obtain ⟨e,he,h⟩ := hN q (by omega) m (by omega) _ hX
  simp only [div_one] at h
  exact ⟨e,he,fun t ht y hy => (h t ht y hy).trans (hK m (by omega))⟩

theorem edge (hη : η ≤ 1) :
    (2:ℝ)^η*firstAngle q ∈ ({firstAngle q,2*firstAngle q} : Set ℝ) := by
  interval_cases η <;> simp

theorem top_bound (hq : 3 ≤ q) (hm : 4 ≤ m) :
    (2:ℝ)^q/2^(q*m) ≤ top q m := by
  have hh : q*m = q*(m-2)+q+q := by
    rw [← mul_add_one,← mul_add_one,show m-2+1+1=m by omega]
  rw [top,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← pow_add,hh]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem identify {f : ℂ} (hq : 3 ≤ q) (hm : 4 ≤ m) (hs : scale_ok q)
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) (hη : η ≤ 1)
    (hr : Near q m (2^η*firstAngle q) e)
    (hz : ‖z‖ ≤ (M:ℝ)/4) (hM : M+12 ≤ m)
    (hx : parameterRay (direction (2^η*firstAngle q)) (2^η/2^((m-3+3)*q)) =
      point q (m-3) f z) : f = e := by
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  have hc : ‖z+(3:ℂ)‖ ≤ (m:ℝ)/2 := by
    have hh := norm_add_le z (3:ℂ)
    norm_num at hh
    have h : (M:ℝ)+12 ≤ m := by exact_mod_cast hM
    linarith
  refine marker hs hm' he hf hc ?_
  have h₀ : point q (m-3) f z = point q m f (z+3) := by
    unfold point
    rw [Nat.cast_sub (show 3 ≤ m by omega),Nat.cast_ofNat,sub_sub,add_comm z]
  rw [show m-3+3=m by omega,mul_comm m,h₀] at hx
  rw [← hx]
  have hl : (2:ℝ)^η ≤ 2^q := pow_le_pow_right₀ (by norm_num) (by omega)
  apply hr
  · exact ⟨div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity),
      (div_le_div_of_nonneg_right hl (by positivity)).trans (top_bound hq hm)⟩
  rw [sub_self,abs_zero]
  positivity

end LeanLibrary.TunedParentChoice
