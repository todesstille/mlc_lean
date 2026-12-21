module

public import LeanLibrary.ComplexDynamics.InletReversal.Inverse

/-! InletReversal — Solve. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletReversal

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

theorem analytic (g : Frame n l m M C δ Y G v h ρ K D R) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hs : s ∈ disc D) :
    AnalyticOnNhd ℂ (mapTime G e k s) (inlet K D) := by
  intro w hw
  have hm := g.ports.markings g.data g.fits
  have ha := analytic_route hm b he hk (a₀ := fun _ => detune e k s) analyticAt_const rfl
    (b₀ := id) (p := w) analyticAt_id hs hw k le_rfl
  have hf := hm.base _ (b.offset he hk hs)
  have hn := (travel hm b he hk hs hw).2
  have hx : route G k (detune e k s) w ≠ 0 := by
    intro he;rw [he,zero_re] at hn;exact lt_irrefl _ hn
  have hh := (transit_analytic (coeff_ne hf) hx).comp
    (f := fun z => route G k (detune e k s) z) ha
  apply hh.congr
  filter_upwards with z
  rw [mapTime,readout,endpointMark,mul_div_cancel₀ _ cv_ne];rfl

theorem solve (g : Frame n l m M C δ Y G v h ρ K D R) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hs : s ∈ disc D)
    (ht : late B D k) (hd : 9*loss K+2 ≤ D/(8*K)/8) :
    ∃ f, Reverse (mapTime G e k s) D s (D/(8*K)) (9*loss K+2) f := by
  have hp : 0 < K := by linarith [b.level.toBounds.large]
  have hD : 0 < D := by linarith [b.large]
  have hh : closedBall (D:ℂ) (2*(D/(8*K))) = inlet K D := by
    unfold inlet
    rw [show 2*(D/(8*K)) = D/(4*K) by ring]
  apply reverse_exists (by positivity) _ _ hd
  · rw [hh]
    exact analytic g b he hk hs
  rw [hh]
  exact fun _ hw => translation g b he hk hs hw ht

end LeanLibrary.InletReversal
