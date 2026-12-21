module

public import LeanLibrary.ComplexDynamics.SatelliteReadback.Endpoint

/-! SatelliteReadback — Clock. -/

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

/-- The synchronized forward relation on the phase disc, with m
reading iterates after the iterate of interest. -/
def Clocked (n m M : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ) (D R : ℝ) (e : ℂ) (k i : ℕ) :=
  ∃ j : ℕ, (j:ℝ) < R+m ∧ ∀ s ∈ disc D,
    let c := plane n (phase e k s)
    (quadraticMap c)^[i+m] c = (quadraticMap c)^[j] (finalPoint n m M C δ Y G e k s)

theorem Clocked.root (h₀ : Clocked n m M C δ Y G D R e k i)
    (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hs : s ∈ disc D) (hu : ‖u‖ = 1) (ht : 0 < t)
    (hc : parameterRay u t = plane n (phase e k s)) :
    problem n m M C δ Y G (squareIter i u) e k (2^i*t) s = 0 := by
  obtain ⟨j,hj,hclock⟩ := h₀
  refine SatelliteReadback.zero g b he hk hs hj ?_
  have h₁ := critical_on_ray hu ht
  rw [hc] at h₁
  have h₂ := upper_iterate hu h₁.1 i
  rw [h₁.2] at h₂
  unfold alignedAt
  dsimp only
  rw [← hclock s hs,add_comm i m,iterate_add_apply,h₂]
  rfl

theorem Clocked.tight (h₀ : Clocked n m M C δ Y G D R e k i)
    (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hs : s ∈ disc D) (hu : ‖u‖ = 1) (ht : 0 < t)
    (hc : parameterRay u t = plane n (phase e k s))
    (hf : h ≤ 2^i*t) (ha : Allowed n l m C δ Y G ρ K D (squareIter i u) (2^i*t)) :
    ‖s+2*D‖ ≤ D/1024 := by
  have h₁ := estimate g b he hk (show ‖squareIter i u‖ = 1 by simp [squareIter,norm_pow,hu]) hf ha
  exact h₁.interior (mem_singleton _) hs (h₀.root g b he hk hs hu ht hc)

/-- No two distinct parameter rays meeting this disc at the same
height can share the specified admissible forward direction. -/
theorem Clocked.injective (h₀ : Clocked n m M C δ Y G D R e k i)
    (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hs : s ∈ disc D) (hu : ‖u‖ = 1) (ht : 0 < t)
    (hc : parameterRay u t = plane n (phase e k s))
    (hf : h ≤ 2^i*t) (ha : Allowed n l m C δ Y G ρ K D (squareIter i u) (2^i*t))
    (hz : z ∈ disc D) (hw : ‖w‖ = 1) (hd : parameterRay w t = plane n (phase e k z))
    (hh : squareIter i u = squareIter i w) : s = z ∧ u = w := by
  have h₁ := estimate g b he hk (show ‖squareIter i u‖ = 1 by simp [squareIter,norm_pow,hu]) hf ha
  have h₂ := h₀.root g b he hk hz hw ht hd
  rw [← hh] at h₂
  have heq : s = z := (h₁.solves (mem_singleton _)).unique
    ⟨hs,h₀.root g b he hk hs hu ht hc⟩ ⟨hz,h₂⟩
  refine ⟨heq,?_⟩
  rw [← phase_value hu ht,← phase_value hw ht,hc,hd,heq]

end LeanLibrary.SatelliteReadback
