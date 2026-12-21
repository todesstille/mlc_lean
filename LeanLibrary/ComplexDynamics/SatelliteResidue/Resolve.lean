module

public import LeanLibrary.ComplexDynamics.SatelliteResidue.Cost

/-! SatelliteResidue — Resolve. -/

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

theorem calibrated (g : Frame n l m M C δ Y G (label id 1 n) h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G (label id 1 n) e) (hM : 0 < M) (hn : 0 < n)
    (hi : InjOn (plane n) (ball (-1:ℂ) ρ)) (hr : room n l N C R) :
    ∃ η d : ℕ, η ≤ 1 ∧ d+η = (M+N)*(n+1)+m ∧
      paramPhase (anchor n N D e F h) = squareIter η (label id 1 n) ∧
      2^d * FlightClock.height n D e F N h = 2^m*h ∧
      ∀ r : ℕ, ∃ j : ℕ, (j:ℝ) < R+m ∧
        (∀ s ∈ disc D,
          let c := plane n (phase e (N+r) s)
          (quadraticMap c)^[d+r*(n+1)] c =
            (quadraticMap c)^[j] (finalPoint n m M C δ Y G e (N+r) s)) ∧
        ∀ t ∈ interval n h,
          let a := FlightClock.step D e F (N+r) t
          let c := plane n a
          (quadraticMap c)^[d+r*(n+1)] c = (quadraticMap c)^[m] (goal n (label id 1 n) a t) := by
  obtain ⟨d,_,hd,hh⟩ := ForwardSatelliteTime.exact g b he hf hM
  have ha : paramPhase (anchor n N D e F h) ∈ parameterAccess (plane n (-1)) := by
    rw [FlightClock.labels g b hn (PrimaryRayTails.formal hn) hi,hf]
    rcases he with rfl|rfl <;> simp
  obtain ⟨η,hη,hθ⟩ := shift hn ha
  refine ⟨η,d,hη,?_,hθ,hd,hh⟩
  have ht : h ∈ interval n h := left_mem_Icc.mpr (order n g.ht)
  have hc := (hh 0).choose_spec.2.2 h ht
  simp only [Nat.add_zero,Nat.zero_mul] at hc
  have hp : 0 < FlightClock.height n D e F N h :=
    pos_of_mul_pos_right (hd.trans_gt (mul_pos (by positivity) g.ht)) (by positivity)
  obtain ⟨hu,hg⟩ := FlightClock.motion g b he hf le_rfl ht
  obtain ⟨hl,hr'⟩ := initial_cost g hu hr hη hp hc hg
  have he' := FlightClock.read g b he hf le_rfl ht
  rw [hθ] at he'
  have hv := first_edge hn
  have hw := compare_angles hv.1 (iterated_direction hv.1 η) hp he' (g.free _ hu) hc
  exact resolve hv (Nat.succ_pos n) hw hl hr'

end LeanLibrary.SatelliteResidue
