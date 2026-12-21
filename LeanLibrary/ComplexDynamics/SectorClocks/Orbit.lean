module

public import LeanLibrary.ComplexDynamics.SectorClocks.Tiling

/-! SectorClocks — Orbit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SectorClocks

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

open LeanLibrary.SectorIdentification

open LeanLibrary.DilationChain

/-- Every part of the swept band stays in the small disk of the
horn throughout the transit, with no factor depending on its length. -/
theorem small (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hs : s ∈ disc D) {L : ℂ} (hχ : Pulled G (phase e k s) k D K L S ψ χ)
    (hi : i ≤ k) (hz : z ∈ S) :
    ‖(horn G (phase e k s))^[i] (χ z)‖ < 1/100000 := by
  have hm := g.ports.markings g.data g.fits
  have hf := hm.base _ (b.offset he hk hs)
  have ht := (InletOrbitClock.travel hm b he hk hs (inlet_mem b hχ hz)).1 i hi
  rw [InletOrbitClock.physical,show phase e k s = phaseOf (detune e k s) from rfl,
    decode G hf,norm_mul,← show phase e k s = phaseOf (detune e k s) from rfl] at ht
  norm_num [criticalValue,norm_div,QuantitativeInverse.radius] at ht
  linarith

theorem regular (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hs : s ∈ disc D) {L : ℂ} (hχ : Pulled G (phase e k s) k D K L S ψ χ) :
    ∀ i ≤ k, AnalyticOnNhd ℂ (fun z => (horn G (phase e k s))^[i] (χ z)) S := by
  have hu : phase e k s ∈ ball (-1:ℂ) δ := ball_subset_ball g.fits
    (centered.mpr (b.offset he hk hs))
  intro i hi
  induction i with
  | zero => exact hχ.chart.analytic
  | succ i ih =>
    intro z hz
    have hh := small g b he hk hs hχ (by omega : i ≤ k) hz
    have hm : (horn G (phase e k s))^[i] (χ z) ∈ ball (0:ℂ) (3/2) :=
      mem_ball_zero_iff.mpr (by linarith)
    simp only [iterate_succ_apply']
    exact (g.data.analytic _ ⟨hu,hm⟩).comp
      (f := fun x => (phase e k s,(horn G (phase e k s))^[i] (χ x)))
      (analyticAt_const.prod (ih (by omega) z hz))

end LeanLibrary.SectorClocks
