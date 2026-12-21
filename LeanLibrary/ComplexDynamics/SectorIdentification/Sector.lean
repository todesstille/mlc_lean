module

public import LeanLibrary.ComplexDynamics.ClockPullback.Result

/-! The lifted external chart agrees with the physical sector on the whole complex band. -/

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

/-- The angular aperture is relative to height. Its closed sector is
convex, so the real axis determines analytic functions on all of it. -/
theorem convex_sector (n : ℕ) (h τ : ℝ) : Convex ℝ (ProjectedBand.sector n h τ) := by
  rintro x ⟨⟨hx,hx'⟩,hx''⟩ y ⟨⟨hy,hy'⟩,hy''⟩ a b ha hb he
  have ht : ProjectedBand.turns (a • x+b • y) =
      a*ProjectedBand.turns x + b*ProjectedBand.turns y := by
    simp only [ProjectedBand.turns,add_im,smul_im,smul_eq_mul]
    ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [add_re,smul_re,smul_re,smul_eq_mul,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun z => z*h) he]
  · rw [add_re,smul_re,smul_re,smul_eq_mul,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hx' ha,mul_le_mul_of_nonneg_left hy' hb,
      congrArg (fun z => z*(2^(n+1)*h)) he]
  rw [ht,add_re,smul_re,smul_re,smul_eq_mul,smul_eq_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx'' ha)
    (mul_le_mul_of_nonneg_left hy'' hb)).trans (by apply le_of_eq;ring)

theorem identify (hh : 0 < h) (ht : 0 < τ)
    (hf : AnalyticOnNhd ℂ f (ProjectedBand.sector n h τ))
    (hg : AnalyticOnNhd ℂ ψ (ProjectedBand.sector n h τ))
    (he : ∀ t ∈ interval n h, f t = ψ t) :
    EqOn f ψ (ProjectedBand.sector n h τ) := by
  have ha : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] h) (𝓝[≠] (h:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun e => (ne_of_gt (show h < x from hx)) (ofReal_injective e)
  have hl : h < (2:ℝ)^(n+1)*h := lt_mul_of_one_lt_left hh (ProjectedBand.big n)
  refine hf.eqOn_of_preconnected_of_frequently_eq hg (convex_sector n h τ).isPreconnected
    (band_subset hh ht n ⟨h,left_mem_Icc.mpr hl.le,rfl⟩)
    (ha.frequently (Eventually.frequently ?_))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with t h₁ h₂
  exact he _ ⟨(show h < t from h₁).le,(show t < _ from h₂).le⟩

end LeanLibrary.SectorIdentification
