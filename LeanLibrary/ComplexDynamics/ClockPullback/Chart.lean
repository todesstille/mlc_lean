module

public import LeanLibrary.ComplexDynamics.ClockPullback.Lock

/-! ClockPullback — Chart. -/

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

theorem stable (b : Start B K D ρ N)
    (hf : base G (detune e k s) ∈ baseClass)
    (hφ : Reverse (mapTime G e k s) D s (D/(8*K)) (9*loss K+2) φ)
    (hx : x ∈ targets G e k s D K) (hn : x ≠ 0) :
    AnalyticAt ℂ (inverseMark G e k s φ) x ∧
      ∀ᶠ z in 𝓝 x, z ∈ targets G e k s D K := by
  let y := readout G (phase e k s) x
  have ha : AnalyticAt ℂ (readout G (phase e k s)) x :=
    (transit_analytic (coeff_ne hf) (mul_ne_zero cv_ne hn)).comp
      (f := fun z => criticalValue*z) (analyticAt_const.fun_mul analyticAt_id)
  have hy : y ∈ ball ((D:ℂ)+s) (D/(8*K)/8) := hx
  have hw : φ y ∈ inlet K D := by
    have hh := (hφ.solves y (ball_subset_closedBall hy)).1
    rw [show 2*(D/(8*K)) = D/(4*K) by ring] at hh
    exact hh
  have hn' := (InletOrbitClock.inside b hw).2.2
  have hl : AnalyticAt ℂ (launch G (detune e k s)) (φ y) :=
    (transit_analytic (coeff_ne hf) hn').div_const
  exact ⟨hl.comp (f := φ ∘ readout G (phase e k s))
    ((hφ.analytic _ hy).comp (f := readout G (phase e k s)) ha),
    ha.continuousAt.eventually (isOpen_ball.eventually_mem hy)⟩

/-- This transfer needs only a chart for the horn, and no global
dynamical ray or polynomial. The lift still has the same short clock. -/
theorem lift_chart {L : ℂ} (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hk : N ≤ k) (hs : s ∈ disc D)
    (hf : base G (detune e k s) ∈ baseClass)
    (hφ : Reverse (mapTime G e k s) D s (D/(8*K)) (9*loss K+2) φ)
    (hd : budget B ≤ D/(8*K)) (hb : 9*loss K+2 ≤ D/(8*K)/8)
    (hψ : Chart (horn G (phase e k s)) L S ψ)
    (ht : ∀ z ∈ S, ψ z ∈ targets G e k s D K ∧ ψ z ≠ 0) :
    let χ := inverseMark G e k s φ ∘ ψ
    Chart (horn G (phase e k s)) L S χ ∧
      ∀ z ∈ S, (horn G (phase e k s))^[k] (χ z) = ψ z ∧
        ‖readout G (phase e k s) (χ z) - D‖ ≤ D/(8*K) := by
  intro χ
  let F := horn G (phase e k s)
  have hr (z) (hz : z ∈ S) :=
    stable b hf hφ (ht z hz).1 (ht z hz).2
  have hc (z) (hz : z ∈ S) : ∀ᶠ w in 𝓝 z, ψ w ∈ targets G e k s D K :=
    (hψ.analytic _ hz).continuousAt.eventually (hr z hz).2
  have hsol (z) (hz : z ∈ S) := solve hf hφ hb (ht z hz).1
  refine ⟨?_,hsol⟩
  apply hψ.pull (π₀ := F^[k])
  · exact fun z hz => (hr _ hz).1.comp (hψ.analytic _ hz)
  · exact fun z hz => (hc z hz).mono fun _ hw => (solve hf hφ hb hw).1
  · intro z _ _
    exact Eventually.of_forall fun y => (iterate_succ_apply F k y).symm.trans
      (iterate_succ_apply' F k y)
  intro z hz hL
  let A := locked G e k s D K
  have hin : InjOn (F^[k]) A :=
    (show LeftInvOn (inverseMark G e k s φ) (F^[k]) A from fun _ hx => lock hf hφ hx).injOn
  refine ⟨A,hin,?_⟩
  have hm : Continuous (fun w : ℂ => L*w) := by fun_prop
  filter_upwards [hc z hz,(hm.tendsto z).eventually (hc _ hL),hψ.law z hz hL]
    with w hw hw' hw''
  obtain ⟨h₁,h₂⟩ := solve hf hφ hb hw
  obtain ⟨h₃,h₄⟩ := solve hf hφ hb hw'
  have heq : F^[k] (F (χ w)) = ψ (L*w) :=
    (iterate_succ_apply F k _).symm.trans ((iterate_succ_apply' F k _).trans
      ((congrArg F h₁).trans hw''))
  have hK : 0 < K := by linarith [b.level.toBounds.unit]
  have hD : 0 < D := by linarith [b.large]
  refine ⟨⟨advance_one b he hk hs hf hd h₂,heq.symm ▸ hw'⟩,⟨?_,h₃.symm ▸ hw'⟩⟩
  rw [inlet,mem_closedBall,dist_eq_norm]
  exact h₄.trans (by gcongr;linarith)

end LeanLibrary.ClockPullback
