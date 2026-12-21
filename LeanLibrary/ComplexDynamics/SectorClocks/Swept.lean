module

public import LeanLibrary.ComplexDynamics.SectorClocks.Orbit

/-! SectorClocks — Swept. -/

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

theorem unique_germ (hh : 0 < h) (ht : 0 < τ)
    (hf : AnalyticOnNhd ℂ f (ProjectedBand.sector n h τ))
    (hg : AnalyticOnNhd ℂ ψ (ProjectedBand.sector n h τ))
    (he : EqOn f ψ (ProjectedBand.sector n h τ))
    (hz : z ∈ ProjectedBand.sector n h τ) : f =ᶠ[𝓝 z] ψ := by
  let L := ProjectedBand.factor n
  have hl : h < L*h := lt_mul_of_one_lt_left hh (ProjectedBand.big n)
  have hn : (ProjectedBand.sector n h τ).Nontrivial :=
    ⟨h,band_subset hh ht n ⟨h,left_mem_Icc.mpr hl.le,rfl⟩,
      ↑(L*h),band_subset hh ht n ⟨L*h,right_mem_Icc.mpr hl.le,rfl⟩,
      ofReal_injective.ne hl.ne⟩
  have hp := (convex_sector n h τ).isPreconnected.preperfect_of_nontrivial hn
  apply ((hf z hz).frequently_eq_iff_eventually_eq (hg z hz)).mp
  rw [frequently_nhdsWithin_iff]
  exact (accPt_iff_frequently.mp (hp z hz)).mono fun _ hw => ⟨he hw.2,hw.1⟩

/-- Both scales are realized by one holomorphic map. The two end
charts agree as germs on nonempty open sectors. -/
structure Swept (G : ℂ → ℂ → ℂ) (u : ℂ) (n k : ℕ) (h τ : ℝ)
    (χ ψ f : ℂ → ℂ) (T : Set ℂ) : Prop where
  opened : IsOpen T
  contains : span n k h τ ⊆ T
  shortClock : Chart (horn G u) (ProjectedBand.factor n) T f
  longClock : Chart ((horn G u)^[k+1]) ((ProjectedBand.factor n : ℂ)^(k+1)) T f
  germ : Extends (horn G u) χ f (ProjectedBand.factor n) (ProjectedBand.sector n h τ) k
  start : ∀ z ∈ ProjectedBand.sector n h τ, f =ᶠ[𝓝 z] χ
  finish : ∀ z ∈ ProjectedBand.sector n h τ,
    ∀ᶠ w in 𝓝 z, f ((ProjectedBand.factor n:ℂ)^k*w) = ψ w
  tiny : ∀ z ∈ span n k h τ, ‖f z‖ < 1/100000

theorem construct (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hs : s ∈ disc D) (ht : 0 < τ)
    (hχ : Pulled G (phase e k s) k D K (ProjectedBand.factor n)
      (ProjectedBand.sector n h τ) ψ χ)
    (hψ : AnalyticOnNhd ℂ ψ (ProjectedBand.sector n h τ)) :
    ∃ f T, Swept G (phase e k s) n k h τ χ ψ f T := by
  have hp : (ProjectedBand.factor n:ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (zero_lt_one.trans (ProjectedBand.big n)).ne'
  have ha := regular g b he hk hs hχ
  obtain ⟨F,hF,U,hu,h₁,h₂,h₃⟩ := DilationChain.both hχ.chart hp (sector_compact g.ht ht n)
    (spaced g.ht n τ) ha
  rw [tiling g.ht] at h₁
  refine ⟨F,U,hu,h₁,h₂,h₃,hF,?_,?_,?_⟩
  · intro z hz
    simpa [EventuallyEq] using hF 0 (Nat.zero_le k) z hz
  · intro z hz
    have hh := unique_germ g.ht ht (ha k le_rfl) hψ (fun _ hw => hχ.returns _ hw) hz
    filter_upwards [hF k le_rfl z hz,hh] with w hw hw' using hw.trans hw'
  rw [← tiling g.ht]
  rintro _ ⟨i,hi,z,hz,rfl⟩
  rw [(hF _ hi _ hz).self_of_nhds]
  exact small g b he hk hs hχ hi hz

end LeanLibrary.SectorClocks
