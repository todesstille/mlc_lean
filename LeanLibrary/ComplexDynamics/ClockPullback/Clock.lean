module

public import LeanLibrary.ComplexDynamics.ClockPullback.Drift

/-! ClockPullback — Clock. -/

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

theorem decode (G : ℂ → ℂ → ℂ) (hf : base G a₁ ∈ baseClass) (x : ℂ) :
    launch G a₁ (readout G (phaseOf a₁) x) = x := by
  change transit (base G a₁) (transit (base G a₁) (criticalValue*x)) / criticalValue = x
  rw [transit_involution hf,mul_div_cancel_left₀ _ cv_ne]

theorem encode (G : ℂ → ℂ → ℂ) (hf : base G a₁ ∈ baseClass) (w : ℂ) :
    readout G (phaseOf a₁) (launch G a₁ w) = w := by
  rw [readout,launch,mul_div_cancel₀ _ cv_ne]
  exact transit_involution hf _

theorem iterate_clock (G : ℂ → ℂ → ℂ) (e s w : ℂ) (k : ℕ) :
    mapTime G e k s w =
      readout G (phase e k s) ((horn G (phase e k s))^[k] (launch G (detune e k s) w)) := by
  rw [mapTime,endpointMark,InletOrbitClock.physical,mul_div_cancel_left₀ _ cv_ne]
  rfl

theorem advance_one (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hk : N ≤ k) (hs : s ∈ disc D)
    (hf : base G (detune e k s) ∈ baseClass)
    (hd : budget B ≤ D/(8*K))
    (hw : ‖readout G (phase e k s) x-D‖ ≤ D/(8*K)) :
    readout G (phase e k s) (horn G (phase e k s) x) ∈ inlet K D := by
  let a := detune e k s
  let w := readout G (phase e k s) x
  have hK : 0 < K := by linarith [b.level.toBounds.unit]
  have hD : 0 < D := by linarith [b.large]
  have hh : w ∈ inlet K D := by
    rw [inlet,mem_closedBall,dist_eq_norm]
    exact hw.trans (by gcongr;linarith)
  have hc := drift_one b he hk hs hf hh
  have hx : transit (base G a) w = criticalValue*x :=
    transit_involution hf _
  change ‖transit (base G a) (twist (base G a) (turn a) (transit (base G a) w))-w‖ ≤
    budget B at hc
  rw [hx,ScaledHornProjection.transition] at hc
  rw [inlet,mem_closedBall,dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ w _).trans
    ((add_le_add (hc.trans hd) hw).trans (by apply le_of_eq;ring))

theorem aim_interior (b : Start B K D ρ N) (hs : s ∈ slab K D)
    (hy : 4*(64*K)*‖y+D‖ ≤ D) :
    y ∈ ball ((D:ℂ)+s) (D/(8*K)/8) := by
  have hp := b.level.toBounds.unit
  have hd : 0 < D := by linarith [b.large]
  have hh : ‖y+D‖ ≤ D/(256*K) := by
    rw [le_div_iff₀ (by linarith : 0 < 256*K),mul_comm,show 256*K = 4*(64*K) by ring]
    exact hy
  rw [mem_ball,dist_eq_norm,show y-(D+s) = y+D-(s+2*D) by ring]
  have hr : D/(8*K)/8 = 4*(D/(256*K)) := by ring
  exact (norm_sub_le_of_le hh (reserve b hs).2).trans_lt
    (by linarith [div_pos hd (by linarith : 0 < 256*K)])

end LeanLibrary.ClockPullback
