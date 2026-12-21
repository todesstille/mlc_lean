module

public import LeanLibrary.ComplexDynamics.ClockPullback.Clock

/-! ClockPullback — Lock. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ClockPullback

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

open LeanLibrary.InletRayIdentity

open LeanLibrary.PrimaryFlightWindow
variable {W₀ : ℂ → ℝ → ℂ}

open LeanLibrary.ExternalBand
open LeanLibrary.ProjectedBand
variable {τ : ℝ}

variable {φ ψ χ : ℂ → ℂ}

def inverseMark (G : ℂ → ℂ → ℂ) (e : ℂ) (k : ℕ) (s : ℂ) (φ : ℂ → ℂ) (x : ℂ) :=
  launch G (detune e k s) (φ (readout G (phase e k s) x))

def targets (G : ℂ → ℂ → ℂ) (e : ℂ) (k : ℕ) (s : ℂ) (D K : ℝ) :=
  {x : ℂ | readout G (phase e k s) x ∈ ball ((D:ℂ)+s) (D/(8*K)/8)}

def locked (G : ℂ → ℂ → ℂ) (e : ℂ) (k : ℕ) (s : ℂ) (D K : ℝ) :=
  {x : ℂ | readout G (phase e k s) x ∈ inlet K D ∧
    (horn G (phase e k s))^[k] x ∈ targets G e k s D K}

variable (b : Start B K D ρ N)
  (hf : base G (detune e k s) ∈ baseClass)
  (hφ : Reverse (mapTime G e k s) D s (D/(8*K)) (9*loss K+2) φ)
include hf hφ

theorem solve (hb : 9*loss K+2 ≤ D/(8*K)/8) (hx : x ∈ targets G e k s D K) :
    (horn G (phase e k s))^[k] (inverseMark G e k s φ x) = x ∧
    ‖readout G (phase e k s) (inverseMark G e k s φ x) - D‖ ≤ D/(8*K) := by
  let y := readout G (phase e k s) x
  have hy : y ∈ closedBall ((D:ℂ)+s) (D/(8*K)/8) := ball_subset_closedBall hx
  have hh := (hφ.solves y hy).2
  rw [iterate_clock] at hh
  have he : (horn G (phase e k s))^[k] (inverseMark G e k s φ x) = x := by
    have hu := congrArg (launch G (detune e k s)) hh
    exact (decode G hf _).symm.trans (hu.trans (decode G hf x))
  refine ⟨he,?_⟩
  have hz : ‖φ y-D‖ ≤ D/(8*K) := by
    have h₁ := mem_closedBall.mp hy
    rw [dist_eq_norm] at h₁
    rw [show φ y-D = φ y-(y-s)+(y-(D+s)) by ring]
    exact (norm_add_le_of_le (hφ.close y hy) h₁).trans
      (by linarith [norm_nonneg (y-((D:ℂ)+s))])
  unfold inverseMark
  rw [show phase e k s = phaseOf (detune e k s) from rfl,encode G hf]
  exact hz

theorem lock (hx : x ∈ locked G e k s D K) :
    inverseMark G e k s φ ((horn G (phase e k s))^[k] x) = x := by
  let w := readout G (phase e k s) x
  let y := readout G (phase e k s) ((horn G (phase e k s))^[k] x)
  have he : mapTime G e k s w = y := by
    rw [iterate_clock]
    exact congrArg (fun z => readout G (phase e k s) ((horn G (phase e k s))^[k] z))
      (decode G hf x)
  have hw : w ∈ closedBall (D:ℂ) (2*(D/(8*K))) := by
    rw [show 2*(D/(8*K)) = D/(4*K) by ring]
    exact hx.1
  have hy := hφ.unique y (ball_subset_closedBall hx.2) w hw he
  exact (congrArg (launch G (detune e k s)) hy.symm).trans (decode G hf x)

end LeanLibrary.ClockPullback
