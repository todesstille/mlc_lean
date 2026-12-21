module

public import LeanLibrary.ComplexDynamics.InletRayBranch.Result

/-! Read a periodic external label from one anchor in a connected family. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletRayIdentity

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℕ} {a : ℕ → ℂ} {B R h : ℝ} {e s : ℂ} {j i k N η : ℕ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

open LeanLibrary.HornReciprocal LeanLibrary.SecondTransitChart LeanLibrary.ReturningHalfPlane
open LeanLibrary.FlightSelection LeanLibrary.OrbitClockIdentity LeanLibrary.PhysicalFlightMarks
variable {c W : ℂ} {v₁ v₂ : ℕ → ℂ}

open LeanLibrary.TerminalTimeLimit

open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.SuccessiveCharts LeanLibrary.ParameterHeight LeanLibrary.SatelliteReadback
open LeanLibrary.SecondPhysicalWindow LeanLibrary.SatelliteResidue LeanLibrary.TransitWindow

open LeanLibrary.TerminalHeightTransfer

open LeanLibrary.ForwardSatelliteTime LeanLibrary.FullTurnLift
open LeanLibrary.RepellingFatou LeanLibrary.ReciprocalFlight LeanLibrary.InfinityJet
variable {y : ℂ} {S T : Set ℂ}

open LeanLibrary.LavaursFibers

open LeanLibrary.InletOrbitClock

open LeanLibrary.InletCalibration

variable {L : ℝ} {u₀ : ℂ → ℂ} {r' : ℕ}

open LeanLibrary.InletHeightGap

open LeanLibrary.DoublePassageDelay

open LeanLibrary.SymmetricDrift LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow
variable {v : ℂ}

open LeanLibrary.InletReversal

open LeanLibrary.InletRayBranch

open LeanLibrary.DynamicalRays LeanLibrary.HighRayLevels LeanLibrary.UpperRayContinuity
open LeanLibrary.ExternalEscape LeanLibrary.ParameterRays LeanLibrary.RayExceptions
open LeanLibrary.PeriodicDirections LeanLibrary.RayDescent LeanLibrary.FlightClock
variable {c₀ x₀ y₀ : ℂ → ℂ} {b₁ : ℂ} {q : ℕ}

/-- A common image and a single anchored lift determine the whole
continuous family if the marked orbit avoids zero. -/
theorem cancel (hs : IsPreconnected S) (hc : ContinuousOn c₀ S) (hx : ContinuousOn x₀ S)
    (hy : ContinuousOn y₀ S) (hb : b₁ ∈ S) (ha : x₀ b₁ = y₀ b₁)
    (hn : ∀ s ∈ S, ∀ j < k, (quadraticMap (c₀ s))^[j] (y₀ s) ≠ 0)
    (he : ∀ s ∈ S, (quadraticMap (c₀ s))^[k] (x₀ s) =
      (quadraticMap (c₀ s))^[k] (y₀ s)) : EqOn x₀ y₀ S := by
  induction k generalizing x₀ y₀ with
  | zero => exact fun _ hh => he _ hh
  | succ k ih =>
    let F (z : ℂ → ℂ) := fun s => quadraticMap (c₀ s) (z s)
    have hF {z : ℂ → ℂ} (h : ContinuousOn z S) : ContinuousOn (F z) S :=
      (h.pow 2).add hc
    have hh : EqOn (F x₀) (F y₀) S := by
      apply ih (hF hx) (hF hy) (by simp [F,ha])
      · intro s h j hj
        exact hn _ h (j+1) (by omega)
      intro s h
      exact he _ h
    have hsgn (s) (h : s ∈ S) : x₀ s = y₀ s ∨ x₀ s = -y₀ s :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel (show x₀ s ^ 2+c₀ s = y₀ s ^ 2+c₀ s from hh h))
    intro s h
    rcases hsgn s h with heq|heq
    · exact heq
    obtain ⟨z,hz,h₀⟩ := hs.intermediate_value₂ hb h (hx.sub hy).norm (hx.add hy).norm
      (by simp [ha]) (by simp [heq])
    have hn' : y₀ z ≠ 0 := hn z hz 0 (by omega)
    have hp : y₀ z+y₀ z ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hn'
    rcases hsgn z hz with hu|hu
    · change ‖x₀ z-y₀ z‖ = ‖x₀ z+y₀ z‖ at h₀
      rw [hu,sub_self,norm_zero] at h₀
      exact (hp (norm_eq_zero.mp h₀.symm)).elim
    change ‖x₀ z-y₀ z‖ = ‖x₀ z+y₀ z‖ at h₀
    rw [hu,neg_add_cancel,norm_zero,show -y₀ z - y₀ z = -(y₀ z+y₀ z) by ring,norm_neg] at h₀
    exact (hp (norm_eq_zero.mp h₀)).elim

end LeanLibrary.InletRayIdentity
