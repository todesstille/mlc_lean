module

public import LeanLibrary.ComplexDynamics.SectorIdentification.Sector

/-! SectorIdentification — Axis. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SectorIdentification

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

open LeanLibrary.ClockPullback

def representative (n : ℕ) (Y : ℂ → ℂ → ℂ) (u x : ℂ) :=
  row n Y u (incomingLog x)

theorem inlet_mem (b : Start B K D ρ N) {L : ℂ}
    (hχ : Pulled G u k D K L S ψ χ) (hz : z ∈ S) :
    readout G u (χ z) ∈ inlet K D := by
  have hp : 0 < K := by linarith [b.level.toBounds.unit]
  have hd : 0 < D := by linarith [b.large]
  rw [inlet,mem_closedBall,dist_eq_norm]
  exact (hχ.read z hz).trans (by gcongr;linarith)

theorem analytic (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hs : s ∈ disc D) {L : ℂ} (hχ : Pulled G (phase e k s) k D K L S ψ χ) :
    AnalyticOnNhd ℂ (fun z => representative n Y (phase e k s) (χ z)) S := by
  intro z hz
  have hu : phase e k s ∈ ball (-1:ℂ) δ := ball_subset_ball g.fits
    (centered.mpr (b.offset he hk hs))
  have hf := (g.ports.markings g.data g.fits).base _ (b.offset he hk hs)
  have hc := (launch_spec b (inlet_mem b hχ hz) hf).1
  change 0 < (launch G (detune e k s) (readout G (phaseOf (detune e k s)) (χ z))).re at hc
  rw [decode G hf] at hc
  obtain ⟨hl,ha,hb,_⟩ := incomingLog_spec hc
  have hr : 3 < (n:ℝ)-C := by linarith [g.room,g.positive,g.norm,Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) l]
  exact OrbitClockIdentity.along (F := row n Y) (g := incomingLog ∘ χ) g.data.sheet (f := fun _ => phase e k s) analyticAt_const
    (hl.comp (hχ.chart.analytic _ hz)) ⟨hu,ha,hb.trans hr⟩

theorem on_axis (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hs : s ∈ slab K D) (ht : t ∈ interval n h) (hτ : 0 < τ)
    (hχ : Pulled G (phase e k s) k D K (ProjectedBand.factor n)
      (ProjectedBand.sector n h τ) (ProjectedBand.chart n m C δ Y v (phase e k s)) χ)
    (hw : Lift n m C δ Y G v e k K D h W₀) :
    representative n Y (phase e k s) (χ t) =
      inletPoint n Y G (detune e k s) (W₀ s t) := by
  have hz := band_subset g.ht hτ n ⟨t,ht,rfl⟩
  have hf := (g.ports.markings g.data g.fits).base _ (b.offset he hk (reserve b hs).1)
  have hh := hw.unique s hs t ht _ (inlet_mem b hχ hz) (by
    rw [iterate_clock,show phase e k s = phaseOf (detune e k s) from rfl,decode G hf,
      ← show phase e k s = phaseOf (detune e k s) from rfl,hχ.returns _ hz,chart_axis]
    rfl)
  rw [inletPoint,← hh,show phase e k s = phaseOf (detune e k s) from rfl,decode G hf]
  rfl

end LeanLibrary.SectorIdentification
