module

public import LeanLibrary.ComplexDynamics.InletRayIdentity.Cancel

/-! InletRayIdentity — Matches. -/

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

theorem match_ray (hs : IsPreconnected S) (hc : ContinuousOn c₀ S)
    (hx : ContinuousOn x₀ S) (hb : b₁ ∈ S) (hu : ‖v‖ = 1)
    (ht : ∀ s ∈ S, potential (c₀ s) 0 < t)
    (ha : x₀ b₁ = upperRay (c₀ b₁) v t)
    (he : ∀ s ∈ S, (quadraticMap (c₀ s))^[k] (x₀ s) =
      upperRay (c₀ s) (squareIter k v) (2^k*t)) :
    ∀ s ∈ S, x₀ s = upperRay (c₀ s) v t := by
  let y := fun b => upperRay (c₀ b) v t
  have hy : ContinuousOn y S := by
    intro b h
    exact (joint_upper hu (c₀ b,t) (ht b h)).comp_continuousWithinAt
      (f := fun z => (c₀ z,t)) ((hc b h).prodMk_nhds continuousWithinAt_const)
  have hn (a) (h : a ∈ S) (j : ℕ) (_ : j < k) : (quadraticMap (c₀ a))^[j] (y a) ≠ 0 := by
    unfold y
    rw [upper_iterate hu (ht _ h)]
    have hp : 0 ≤ potential (c₀ a) 0 := Polynomial.dynamicalGreen_nonneg (by simp) _
    exact upper_nonzero (by simp [squareIter,norm_pow,hu])
      ((ht _ h).trans_le (le_mul_of_one_le_left (hp.trans (ht a h).le)
        (one_le_pow₀ (by norm_num))))
  have hf (a) (h : a ∈ S) := (he a h).trans (upper_iterate hu (ht _ h) k).symm
  exact fun _ h => cancel hs hc hx hy hb ha hn hf h

theorem loop (hv : periodicDirection q v) (j : ℕ) : squareIter (j*q) v = v := by
  induction j with
  | zero => simp [squareIter]
  | succ i ih => rw [Nat.succ_mul,power_add,hv.2,ih]

/-- Pull a delayed equality back to the original periodic angle.
The scale T must be a whole number of the short periods. -/
theorem periodic (hs : IsPreconnected S) (hc : AnalyticOnNhd ℂ c₀ S)
    (hx : AnalyticOnNhd ℂ x₀ S) (hb : b₁ ∈ S) (hu : periodicDirection q v)
    (hH : i = m + j*q + k)
    (ht : ∀ s ∈ S, potential (c₀ s) 0 < t / 2^(j*q))
    (ha : (quadraticMap (c₀ b₁))^[k] (x₀ b₁) = upperRay (c₀ b₁) v (t / 2^(j*q)))
    (he : ∀ s ∈ S, (quadraticMap (c₀ s))^[i] (x₀ s) =
      (quadraticMap (c₀ s))^[m] (upperRay (c₀ s) v t)) :
    ∀ s ∈ S, (quadraticMap (c₀ s))^[k] (x₀ s) = upperRay (c₀ s) v (t / 2^(j*q)) := by
  refine match_ray (k := m+j*q) hs hc.continuousOn (orbit_analytic hc hx k).continuousOn
    hb hu.1 ht ha ?_
  intro s h
  have hh := he s h
  rw [hH,iterate_add_apply] at hh
  have hh' := upper_iterate hu.1 (ht _ h) (j*q)
  rw [loop hu,mul_div_cancel₀ _ (by positivity)] at hh'
  refine hh.trans ?_
  rw [← hh',← iterate_add_apply,upper_iterate hu.1 (ht _ h)]

end LeanLibrary.InletRayIdentity
