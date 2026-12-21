module

public import LeanLibrary.ComplexDynamics.InletParentRay.Time

/-! InletParentRay — Together. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletParentRay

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

/-- The selected angle and the adjustment are simultaneous in the
phase and the entire interval, including both endpoints. -/
theorem match_interval (g : Frame n l m M C δ Y G v h ρ (1024*K) D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hc : Clocked n m M C δ Y G D R e k i) (hi : i+η = (M+k)*(n+1))
    (hη : η ≤ 1) (h₈ : 8 ≤ k)
    (ha : ∀ t ∈ interval n h, ∃ s ∈ disc D,
      parameterRay (squareIter η v) (t / 2^i) = plane n (phase e k s))
    (hl : late B D k) (hd : 9*loss K+2 ≤ D/(1024*K))
    (hw : Lift n m C δ Y G v e k K D h W₀)
    (hR : |(r':ℝ) - ↑(k*(n+1))| ≤ 2*R+m+4) (hr : Transports n D Y G e k r' K)
    (hH : ∀ s ∈ interior (slab K D),
      potential (plane n (phase e k s)) 0 < h / 2^((k-8)*(n+1))) :
    ∃ H : ℕ, |(H:ℝ)-8*(n+1:ℝ)| ≤ 3*R+2*m+4 ∧
      ∀ s ∈ interior (slab K D), ∀ t ∈ interval n h,
        let c := plane n (phase e k s)
        (quadraticMap c)^[H] (inletPoint n Y G (detune e k s) (W₀ s t)) =
          upperRay c v (t / 2^((k-8)*(n+1))) := by
  let J := (k-8)*(n+1)
  have hc' (s) (hs : s ∈ interior (slab K D)) (t) (ht : t ∈ interval n h) :
      potential (plane n (phase e k s)) 0 < t / 2^J :=
    (hH s hs).trans_le (div_le_div_of_nonneg_right ht.1 (by positivity))
  have hap (t) (ht : t ∈ interval n h) : ∃ H : ℕ, ∀ z ∈ interior (slab K D),
      let c := plane n (phase e k z)
      (quadraticMap c)^[H] (inletPoint n Y G (detune e k z) (W₀ z t)) =
        upperRay c v (t / 2^J) := by
    obtain ⟨s,hs,hh⟩ := ha t ht
    exact parent g b he hk hc hi hη h₈ hs ht hh hl hd hw hR hr
      (fun z hz => hc' z hz _ ht)
  choose! a hh using hap
  have ht₀ : h ∈ interval n h := left_mem_Icc.mpr (order n g.ht)
  obtain ⟨s,hs,ha'⟩ := ha h ht₀
  have hu := (interior_hit g b he hk hc hi hs ht₀ ha' hl hd hw).1
  have hv := interior_subset hu
  have hD : 0 < D := by linarith [b.large]
  have gg := shrink hD.le g
  let c := plane n (phase e k s)
  let x := fun w => inletPoint n Y G (detune e k s) w
  have hcont : ContinuousOn x (inlet K D) := by
    intro w h
    exact (regular_pair (relax hD.le gg) b he hk
      (a₀ := fun _ => detune e k s) (b₀ := id)
      (analyticAt_const (𝕜 := ℂ)) rfl (analyticAt_id (𝕜 := ℂ)) hs h).1.continuousAt.continuousWithinAt
  have hfun : ContinuousOn (fun t => potential c (x (W₀ s t))) (interval n h) :=
    (continuous_potential c).comp_continuousOn
      (hcont.comp (hw.continuous s hv) (fun _ ht => hw.member _ hv _ ht))
  have heq : ∀ t ∈ interval n h, a t = a h := by
    apply one_time (i := J) g.ht hfun
    intro t ht
    have hc₁ : (quadraticMap c)^[a t] (x (W₀ s t)) = upperRay c v (t/2^J) := hh t ht s hu
    rw [pow_add,mul_assoc,← quadratic_height,hc₁,upper_height g.angle.1 (hc' s hu _ ht),
      mul_div_cancel₀ _ (by positivity)]
  refine ⟨a h,?_,fun z hz t ht => ?_⟩
  · obtain ⟨j,hj,hf⟩ := hw.physical gg b he hk hr hv ht₀
    exact cost g.ht g.angle.1 (hH _ hu) (hh h ht₀ _ hu) h₈ hR g.norm hj hf
  · rw [← heq t ht]
    exact hh t ht _ hz

end LeanLibrary.InletParentRay
