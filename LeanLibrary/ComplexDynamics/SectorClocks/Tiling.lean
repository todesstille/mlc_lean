module

public import LeanLibrary.ComplexDynamics.SectorIdentification.Result
public import LeanLibrary.ComplexDynamics.DilationChain.Result

/-! Two external clocks on the full sector swept by a long transit. -/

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

/-- The angular aperture is unchanged on every dilate. -/
def span (n k : ℕ) (h τ : ℝ) :=
  {z : ℂ | z.re ∈ Icc h ((ProjectedBand.factor n)^(k+1)*h) ∧
    |ProjectedBand.turns z| ≤ τ*z.re}

theorem scaled (z : ℂ) (t : ℝ) :
    ProjectedBand.turns (t*z) = t*ProjectedBand.turns z := by
  rw [ProjectedBand.turns,ProjectedBand.turns,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero]
  ring

theorem spaced (hh : 0 < h) (n : ℕ) (τ : ℝ) :
    Spaced (ProjectedBand.factor n) (ProjectedBand.sector n h τ) := by
  intro i hi z hz hw
  let L := ProjectedBand.factor n
  have hp := ProjectedBand.big n
  have hL : L < L^i := by
    simpa only [pow_one] using (pow_lt_pow_right₀ hp (show 1 < i by omega))
  have hl := (mul_lt_mul_of_pos_right hL hh).trans_le
    (mul_le_mul_of_nonneg_left hz.1.1 (by unfold L; positivity))
  have hu : (((L:ℂ)^i)*z).re ≤ L*h := hw.1.2
  rw [← ofReal_pow,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hu
  exact hl.not_ge hu

theorem tiling (hh : 0 < h) (n k : ℕ) (τ : ℝ) :
    layers (ProjectedBand.factor n) (ProjectedBand.sector n h τ) k = span n k h τ := by
  let L := ProjectedBand.factor n
  have hl : 1 < L := ProjectedBand.big n
  have hp : 0 < L := zero_lt_one.trans hl
  induction k with
  | zero =>
    rw [DilationChain.first]
    simp only [span,Nat.zero_add,pow_one]
    rfl
  | succ k ih =>
    rw [grow,ih]
    ext z
    have hu : L^(k+1)*h ≤ L^(k+1+1)*h :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl.le (by omega)) hh.le
    have he : L^(k+1+1)*h = L*(L^(k+1)*h) := by rw [pow_succ',mul_assoc]
    constructor
    · rintro (⟨⟨ha,hb⟩,hc⟩|⟨w,⟨⟨ha,hb⟩,hc⟩,rfl⟩)
      · exact ⟨⟨ha,hb.trans hu⟩,hc⟩
      change ((L:ℂ)*w).re ∈ Icc h (L^(k+1+1)*h) ∧
        |ProjectedBand.turns ((L:ℂ)*w)| ≤ τ*((L:ℂ)*w).re
      rw [scaled,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,he,abs_mul,abs_of_pos hp]
      refine ⟨⟨?_,mul_le_mul_of_nonneg_left hb hp.le⟩,?_⟩
      · exact ha.trans (le_mul_of_one_le_left (hh.le.trans ha) hl.le)
      rw [mul_left_comm τ]
      exact mul_le_mul_of_nonneg_left hc hp.le
    rintro ⟨⟨ha,hb⟩,hc⟩
    by_cases h₁ : z.re ≤ L^(k+1)*h
    · exact Or.inl ⟨⟨ha,h₁⟩,hc⟩
    have he' : ((L:ℂ) * (z/L)) = z := mul_div_cancel₀ _ (ofReal_ne_zero.mpr hp.ne')
    refine Or.inr ⟨z/L,⟨?_,?_⟩,he'⟩
    · rw [div_ofReal_re]
      rw [he] at hb
      refine ⟨(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr (by rwa [mul_comm])⟩
      rw [mul_comm]
      have h₂ : L ≤ L^(k+1) := by
        simpa only [pow_one] using pow_le_pow_right₀ hl.le (show 1 ≤ k+1 by omega)
      exact (mul_le_mul_of_nonneg_right h₂ hh.le).trans (not_le.mp h₁).le
    · rw [← he',scaled,abs_mul,abs_of_pos hp,mul_re,ofReal_im,ofReal_re,zero_mul,
        sub_zero,mul_left_comm τ] at hc
      exact le_of_mul_le_mul_left hc hp

end LeanLibrary.SectorClocks
