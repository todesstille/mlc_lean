module

public import LeanLibrary.ComplexDynamics.InletRayBranch.Reserve

/-! InletRayBranch — Regularity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletRayBranch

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

variable (g : Frame n l m M C δ Y G v h ρ K D R) (b : Start B K D ρ N)
  (he : e = 1 ∨ e = -1) (hk : N ≤ k)
include g b he hk

theorem regular_target (hs : s ∈ disc D) :
    (∀ t ∈ interval n h, AnalyticAt ℂ (fun a => target n m C δ Y G v e k a t) s) ∧
    ContinuousOn (target n m C δ Y G v e k s) (interval n h) := by
  let a := detune e k s
  have ha : a ∈ ball (0:ℂ) ρ := b.offset he hk hs
  have hm := g.ports.markings g.data g.fits
  constructor
  · intro t ht
    have hh : AnalyticAt ℂ (uncurry (base G)) (a,0) :=
      hm.regular _ ⟨ha,mem_ball_self (by norm_num [LeanLibrary.QuantitativeInverse.radius])⟩
    have hc : ∀ᶠ u in 𝓝 a, base G u ∈ baseClass := by
      filter_upwards [isOpen_ball.mem_nhds ha] with u hu using hm.base u hu
    have ht' := MovingFlightMarks.reciprocal hh hc (hm.finish t ht _ ha)
      (hm.nonzero b.level ha ht)
    exact ht'.comp (f := detune e k) (FlightSelection.regular (by linarith [b.large]) hs _ _)
  intro t ht
  exact ((transit_analytic (coeff_ne (hm.base a ha)) (hm.nonzero b.level ha ht)).continuousAt)
    |>.comp_continuousWithinAt (hm.heights _ ha t ht)

/-- Analytic dependence along arbitrary analytic changes of the
starting coordinate. -/
theorem composed {H : ℂ → ℂ} (hs : s ∈ disc D)
    (ha : AnalyticAt ℂ H s) (hw : H s ∈ inlet K D) :
    AnalyticAt ℂ (fun x => mapTime G e k x (H x)) s := by
  let a := detune e k s
  have hu : a ∈ ball (0:ℂ) ρ := b.offset he hk hs
  have hm := g.ports.markings g.data g.fits
  have hh : AnalyticAt ℂ (uncurry (base G)) (a,0) :=
    hm.regular _ ⟨hu,mem_ball_self (by norm_num [LeanLibrary.QuantitativeInverse.radius])⟩
  have hd := FlightSelection.regular (by linarith [b.large] : 0 < D) hs k e
  have ht := analytic_route hm b he hk hd rfl ha hs hw k le_rfl
  have hf : AnalyticAt ℂ (uncurry (base G ∘ detune e k)) (s,0) := by
    have hp : AnalyticAt ℂ (fun z : ℂ × ℂ => (detune e k z.1,z.2)) (s,0) :=
      (hd.comp (x := (s,(0:ℂ))) (f := Prod.fst) analyticAt_fst).prod analyticAt_snd
    exact hh.comp (f := fun z : ℂ × ℂ => (detune e k z.1,z.2)) (x := (s,0)) hp
  have hc : ∀ᶠ u in 𝓝 s, (base G ∘ detune e k) u ∈ baseClass := by
    filter_upwards [hd.continuousAt.eventually (isOpen_ball.mem_nhds hu)] with u h
    exact hm.base _ h
  have hn := (travel hm b he hk hs hw).2
  have hx : route G k (detune e k s) (H s) ≠ 0 := by
    intro hy;rw [hy,zero_re] at hn;exact lt_irrefl _ hn
  apply (MovingFlightMarks.reciprocal hf hc ht hx).congr
  filter_upwards with z
  rw [mapTime,readout,endpointMark,mul_div_cancel₀ _ cv_ne];rfl

end LeanLibrary.InletRayBranch
