module

public import LeanLibrary.ComplexDynamics.SecondPhysicalWindow.Offset

/-! SecondPhysicalWindow — Result. -/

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

/-- The iterate is independent of the variable in the full phase disc.
The incoming ray is allowed any offset from the associated parent ray. -/
theorem at_offset (g : Frame n l m M C δ Y G (label id 1 n) h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G (label id 1 n) e) (hM : 0 < M) (hn : 0 < n)
    (hi : InjOn (plane n) (ball (-1:ℂ) ρ)) (hr : room n l N C R) :
    ∃ η : ℕ, η ≤ 1 ∧ paramPhase (anchor n N D e F h) = squareIter η (label id 1 n) ∧
      ∀ r : ℕ, ∃ i j : ℕ, (j:ℝ) < R+m ∧ i+η = (M+N+r)*(n+1)+m ∧
        ∀ s ∈ disc D, ∀ y t : ℝ, 0 < t →
          let c := plane n (phase e (N+r) s)
          parameterRay (direction (2^η*firstAngle (n+1)+y)) t = c →
            potential c 0 < 2^i*t ∧
            upperRay c (direction (2^m*firstAngle (n+1)+2^i*y)) (2^i*t) =
              (quadraticMap c)^[j] (finalPoint n m M C δ Y G e (N+r) s) := by
  obtain ⟨η,d,hη,hd,hθ,_,hclock⟩ := calibrated g b he hf hM hn hi hr
  refine ⟨η,hη,hθ,fun r ↦ ?_⟩
  obtain ⟨j,hj,hc,_⟩ := hclock r
  have ht : d+r*(n+1)+η = (M+N+r)*(n+1)+m := by rw [add_mul]; omega
  refine ⟨_,j,hj,ht,fun s hs y t hpos ha ↦ ?_⟩
  obtain ⟨hl,hu⟩ := travel hn ht hpos ha
  exact ⟨hl,hu.symm.trans (hc s hs)⟩

end LeanLibrary.SecondPhysicalWindow
