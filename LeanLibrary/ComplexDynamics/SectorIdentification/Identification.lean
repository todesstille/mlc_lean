module

public import LeanLibrary.ComplexDynamics.SectorIdentification.Axis

/-! SectorIdentification — Identification. -/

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

theorem full {d j : ℕ} (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hs : s ∈ slab K D) (hτ : 0 < τ)
    (hχ : Pulled G (phase e k s) k D K (ProjectedBand.factor n)
      (ProjectedBand.sector n h τ) (ProjectedBand.chart n m C δ Y v (phase e k s)) χ)
    (hw : Lift n m C δ Y G v e k K D h W₀)
    (hc : potential (plane n (phase e k s)) 0 < h / 2^j)
    (ha : ∀ t ∈ interval n h,
      (quadraticMap (plane n (phase e k s)))^[d]
        (inletPoint n Y G (detune e k s) (W₀ s t)) =
      upperRay (plane n (phase e k s)) v (t / 2^j)) :
    ∀ z ∈ ProjectedBand.sector n h τ,
      let u := phase e k s
      let c := plane n u
      (quadraticMap c)^[d] (representative n Y u (χ z)) =
        stripRay v c (z / (2:ℂ)^j) := by
  let c := plane n (phase e k s)
  have hh : AnalyticOnNhd ℂ (fun z => stripRay v c (z/(2:ℂ)^j))
      (ProjectedBand.sector n h τ) := by
    intro z hz
    have hu : potential c 0 < (z/(2:ℂ)^j).re := by
      rw [show (2:ℂ)^j = ↑((2:ℝ)^j) by simp,div_ofReal_re]
      exact hc.trans_le (div_le_div_of_nonneg_right hz.1.1 (by positivity))
    exact (ray_regular g.angle.1 hu).2.1.comp (f := fun z : ℂ => z/(2:ℂ)^j) analyticAt_id.div_const
  have h₀ := analytic g b he hk (reserve b hs).1 hχ
  have h₁ := orbit_analytic (c := fun _ => c) analyticOnNhd_const h₀ d
  have h₂ := identify g.ht hτ h₁ hh (by
    intro t ht
    rw [on_axis g b he hk hs ht hτ hχ hw,
      show (t:ℂ)/(2:ℂ)^j = ↑(t/(2:ℝ)^j) by simp,real_axis]
    exact ha _ ht)
  exact fun _ hz => h₂ hz

theorem shrink (hd : 0 ≤ D)
    (hS : ProjectedBand.Window n l m C δ Y G v h ρ (1024*K) D R S) :
    ProjectedBand.Window n l m C δ Y G v h ρ (64*K) D R S := by
  refine ⟨hS.height,?_⟩
  intro u hu z hz
  obtain ⟨ha,hb,hc,hd'⟩ := hS.safe _ hu _ hz
  exact ⟨ha,hb,hc,by linarith⟩

end LeanLibrary.SectorIdentification
