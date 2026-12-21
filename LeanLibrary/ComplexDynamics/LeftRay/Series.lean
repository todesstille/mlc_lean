module

public import LeanLibrary.ComplexDynamics.SignedTip.Result

/-! The last moving iterate on a dyadic parameter ray stays left of the imaginary axis. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LeftRay

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

open LeanLibrary.CenterContact
variable {d D₀ Y : ℝ}

open LeanLibrary.HeightBarrier LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge
open LeanLibrary.SheetEscape LeanLibrary.TransitArcs LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets

open LeanLibrary.CenterHistory
variable {P : ℂ → ℂ} {V : Set ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.OuterBridge LeanLibrary.CenterRadius
variable {K : Set ℂ}

open LeanLibrary.CompanionTip LeanLibrary.ArmExterior LeanLibrary.CanonicalRays
open LeanLibrary.CanonicalFixedMarks LeanLibrary.RayPersistence LeanLibrary.ZeroRayLanding
open LeanLibrary.DynamicalRays

open LeanLibrary.Tuning.CriticalRay LeanLibrary.ClosedRay LeanLibrary.ExternalEscape
open LeanLibrary.MovingRayTurn LeanLibrary.ParameterRays LeanLibrary.ChildRayPortrait

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalPotential
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants LeanLibrary.HighContraction LeanLibrary.HighSeriesLimit
open LeanLibrary.ExteriorStability LeanLibrary.ScaledIteration LeanLibrary.HighInjectivity
open LeanLibrary.RayQuadrant LeanLibrary.HighRayLevels
variable {c : ℂ} {H₀ : ℕ → ℂ → ℂ} {σ : ℝ}

open LeanLibrary.ExternalContraction

theorem signs (hc : c.im ≠ 0) (h : HighChain c H₀) (n : ℕ) :
    ∀ x ∈ Ioo (0:ℝ) 1, 0 < (H₀ n x).re ∧ c.im*(H₀ n x).im ≤ 0 := by
  induction n with
  | zero =>
    intro x _
    rw [h.initial]
    norm_num
  | succ n ih =>
    have hv (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : c.im*((H₀ (n+1) x)^2).im < 0 := by
      have hr := basin_range c
      have hs : basinRadius c*x^2 ∈ Ioo (0:ℝ) 1 :=
        ⟨mul_pos hr.1 (sq_pos_of_pos hx.1),
          (mul_le_of_le_one_left (sq_nonneg _) hr.2).trans_lt (by nlinarith [hx.1,hx.2])⟩
      have hh := (ih _ hs).2
      rw [h.step n _ (real_disk ⟨hx.1.le,hx.2⟩),scaledRadicand,radiusStep,scaledParameter,
        ← ofReal_pow,← ofReal_mul,← ofReal_pow,sub_im,im_mul_ofReal,im_mul_ofReal]
      have hp := mul_pos (mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_pos hr.1)) (sq_pos_of_pos hx.1)
      linarith
    have hu := positive_real_part (h.valid (n+1)).analytic (h.valid (n+1)).start.2
      (fun _ hx => real_disk hx) (fun x hx he => by
        have hi := hv x hx
        rw [sq,mul_im,he] at hi
        simp at hi)
    intro x hx
    refine ⟨hu _ hx,le_of_not_gt fun h' => ?_⟩
    have hi := hv x hx
    rw [sq,mul_im] at hi
    linarith [mul_pos (hu x hx) h']

theorem numerator (hc : c.im ≠ 0) (hs : σ ∈ Ioo (0:ℝ) 1) :
    0 ≤ (basinSeries c σ).re ∧ c.im*(basinSeries c σ).im ≤ 0 := by
  obtain ⟨F,h⟩ := high_chain c
  obtain ⟨s,g,hl⟩ := bounded_subsequence (fun n => (h.valid n).analytic)
    (fun n => (h.valid n).bounded)
  have he := high_continue (c := c) hl.analytic (fun z hz =>
    high_identity h hl (seed_invariant hz).1 (high_shift h hl hz))
  have hg : HighSeries c g :=
    ⟨hl.analytic,high_limit_one h hl he,bounded_limit (fun n => (h.valid n).bounded) hl,he⟩
  have hm := real_disk (s := σ) ⟨hs.1.le,hs.2⟩
  rw [high_unique (basin_series c) hg hm]
  have hh := hl.3.tendsto_at hm
  exact ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hh)
    (Eventually.of_forall fun n => (signs hc h (s n) σ hs).1.le),
    le_of_tendsto ((Complex.continuous_im.continuousAt.tendsto.comp hh).const_mul c.im)
      (Eventually.of_forall fun n => (signs hc h (s n) σ hs).2)⟩

end LeanLibrary.LeftRay
