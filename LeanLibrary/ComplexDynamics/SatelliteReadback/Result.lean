module

public import LeanLibrary.ComplexDynamics.SatelliteReadback.Clock

/-! SatelliteReadback — Result. -/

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

theorem reindex : plane n (phase e k s) = plane (n+1) (e / ((k:ℂ)-s)) := by
  rw [LeanLibrary.PrimaryRayTails.translate]
  simp [phase,phaseOf,detune,add_comm]

/-- At every return number, every parameter height in the scaled
interval is realized on the same marked parent ray. -/
theorem clocks (g : Frame n l m M C δ Y G (label id 1 n) h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G (label id 1 n) e) (hM : 0 < M) (hn : 0 < n)
    (hi : InjOn (plane n) (ball (-1:ℂ) ρ)) (hr : room n l N C R) :
    ∃ η : ℕ, η ≤ 1 ∧ paramPhase (anchor n N D e F h) = squareIter η (label id 1 n) ∧
      ∀ r : ℕ, ∃ i : ℕ, i+η = (M+N+r)*(n+1) ∧ Clocked n m M C δ Y G D R e (N+r) i ∧
        ∀ t : ℝ, 2^i*t ∈ interval n h → ∃ s ∈ disc D,
          parameterRay (squareIter η (label id 1 n)) t = plane n (phase e (N+r) s) := by
  obtain ⟨η,d,hη,hd,hθ,hh,hc⟩ := SatelliteResidue.calibrated g b he hf hM hn hi hr
  have hp : 1 ≤ (M+N)*(n+1) := Nat.succ_le_iff.mpr (by positivity)
  have heq : d = m + ((M+N)*(n+1)-η) := by omega
  rw [heq,pow_add,mul_assoc] at hh
  have h₀ := mul_left_cancel₀ (by positivity : (2:ℝ)^m ≠ 0) hh
  refine ⟨η,hη,hθ,fun r => ?_⟩
  let i := (M+N)*(n+1)-η+r*(n+1)
  have h₁ : i+m = d+r*(n+1) := by unfold i; omega
  obtain ⟨j,hj,hj',_⟩ := hc r
  refine ⟨i,by rw [add_mul];unfold i;omega,⟨j,hj,by rw [h₁];exact hj'⟩,?_⟩
  intro t ht
  have hb : 2^i*t/h ∈ Icc (1:ℝ) (2^(n+1)) :=
    ⟨(one_le_div g.ht).mpr ht.1,(div_le_iff₀ g.ht).mpr ht.2⟩
  obtain ⟨s,hs,hs'⟩ := FlightClock.tracked g b he hf r _ hb
  have hu : FlightClock.height n D e F N h*(2^i*t/h)/2^(r*(n+1)) = t := by
    have hh' := g.ht
    unfold i
    rw [pow_add]
    field_simp
    linear_combination t*h₀
  refine ⟨s,disc_iff.mpr (by linarith [b.large]),?_⟩
  rw [hu,hθ] at hs'
  rw [reindex]
  exact hs'

end LeanLibrary.SatelliteReadback
