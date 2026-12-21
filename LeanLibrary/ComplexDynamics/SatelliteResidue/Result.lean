module

public import LeanLibrary.ComplexDynamics.SatelliteResidue.Resolve

/-! SatelliteResidue — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteResidue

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

/-- The extra iterate at the two primary directions is the only
ambiguity in the starting parameter height. -/
theorem ray_time {a : ℝ} (hd : d+η = (M+N)*(n+1)+m)
    (ht : 2^d*a = 2^m*PrimaryFlightWindow.startHeight n M) :
    2^((2*M+N+3)*(n+1))*a = 2^η := by
  have hh : 2^((M+3)*(n+1))*(2^d*a) = 2^m := by
    rw [ht,PrimaryFlightWindow.startHeight,TransitWindow.factor,mul_comm (M+3)]
    field_simp
  apply mul_left_cancel₀ (by positivity : (2:ℝ)^m ≠ 0)
  rw [← mul_assoc,← pow_add,
    show m+(2*M+N+3)*(n+1) = η+((M+3)*(n+1)+d) by
      rw [show (2*M+N+3)*(n+1) = (M+N)*(n+1)+(M+3)*(n+1) by ring];omega,
    pow_add,pow_add,mul_assoc,mul_assoc,hh,mul_comm]

/-- The window height has an explicit dyadic normalization, including
one extra power of two if the selected direction is the second edge. -/
theorem synchronized (g : Frame n l m M C δ Y G (label id 1 n)
    (PrimaryFlightWindow.startHeight n M) ρ K M R)
    (b : Start B K M ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G (label id 1 n) e) (hM : 0 < M) (hn : 0 < n)
    (hi : InjOn (plane n) (ball (-1:ℂ) ρ)) (hr : room n l N C R) :
    ∃ η : ℕ, η ≤ 1 ∧ ∀ r : ℕ, ∀ b' ∈ Icc (1:ℝ) (2^(n+1)),
    ∃ z : ℂ, ‖z‖ ≤ (M:ℝ)/1024 ∧
      parameterRay (squareIter η (label id 1 n)) (2^η * b' / 2^((N+r+2*M+3)*(n+1))) =
        plane (n+1) (e / (((N+r+2*M:ℕ):ℂ)-z)) := by
  obtain ⟨η,d,hη,hd,hθ,hh,_⟩ := calibrated g b he hf hM hn hi hr
  have ht := ray_time hd hh
  refine ⟨η,hη,?_⟩
  intro r b' hb
  obtain ⟨s,hs,he'⟩ := FlightClock.tracked g b he hf r b' hb
  refine ⟨s+2*M,by simpa using hs,?_⟩
  rw [hθ] at he'
  have hg : (2:ℝ)^η * b' / 2^((N+r+2*M+3)*(n+1)) =
      FlightClock.height n M e F N (PrimaryFlightWindow.startHeight n M)*b'/2^(r*(n+1)) := by
    rw [show (N+r+2*M+3)*(n+1) = (2*M+N+3)*(n+1)+r*(n+1) by ring,pow_add,← ht]
    field_simp
  rw [hg,he']
  push_cast
  ring_nf

end LeanLibrary.SatelliteResidue
