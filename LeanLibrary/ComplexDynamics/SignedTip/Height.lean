module

public import LeanLibrary.ComplexDynamics.SignedTip.Base
public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Result

/-! SignedTip — Height. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedTip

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

theorem uniform_height (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, ‖t‖ ≤ B →
      |(n:ℝ)^3 * (OuterBridge.plane n t).im - 2*Real.pi^2*(t.im+Real.pi)| < ε := by
  let R := |B|+1
  have hr : 0 < R := by unfold R;positivity
  filter_upwards [uniform_chord R (show 0 < ε/2/R by positivity),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R),
    Metric.tendsto_nhds.mp base_limit (ε/2) (by positivity)] with n hn hm hb
  intro t ht
  have hu : ‖t‖ ≤ R := (ht.trans (le_abs_self B)).trans (le_add_of_nonneg_right zero_le_one)
  have he (z : ℂ) (hz : ‖z‖ ≤ R) : (n:ℂ)-z ≠ 0 :=
    sub_ne_zero.mpr (fun h => by rw [← h,Complex.norm_natCast] at hz;linarith)
  have hf := MeridianArc.factor (he t hu) (he 0 (by rw [norm_zero];exact hr.le))
  rw [sub_zero] at hf
  have hl : |((chord n t 0 - slope₀)*t).im| < ε/2 := by
    apply lt_of_le_of_lt (abs_im_le_norm _)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ hr).mp (hn _ _ hu (by rw [norm_zero];exact hr.le)))
  rw [sub_mul,← hf,sub_im,real_slope,im_ofReal_mul,show (n:ℂ)^3 = ((n:ℝ)^3:ℝ) by
    push_cast;rfl,im_ofReal_mul,sub_im] at hl
  rw [Real.dist_eq] at hb
  rw [abs_lt] at hl hb ⊢
  constructor <;> linarith

theorem upper_sign (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, ‖t‖ ≤ B → ε ≤ t.im+Real.pi →
      0 < (OuterBridge.plane n t).im ∧ 0 < (turn (angle n t)).im := by
  filter_upwards [uniform_height B (show 0 < 2*Real.pi^2*ε by positivity),
    angle_small B (by norm_num : (0:ℝ) < 1/10),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B)] with n hn hm hN
  intro t ht h
  refine ⟨?_,(OuterBridge.upper hN ht (mem_ball_zero_iff.mp
    (hm _ (mem_closedBall_zero_iff.mpr ht)).1)).1⟩
  have hp := (abs_lt.mp (hn t ht)).1
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*Real.pi^2 by positivity)
  exact pos_of_mul_pos_right (show 0 < (n:ℝ)^3*(OuterBridge.plane n t).im by linarith)
    (by positivity)

end LeanLibrary.SignedTip
