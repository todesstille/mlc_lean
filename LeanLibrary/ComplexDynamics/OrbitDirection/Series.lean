module

public import LeanLibrary.ComplexDynamics.RayLink.Result

/-! External angular control beyond the critical escape level. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrbitDirection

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

open LeanLibrary.LeftRay LeanLibrary.SignedTip

open LeanLibrary.RayWindow

open LeanLibrary.DyadicTrace
variable {Q : ℂ → ℂ}

open LeanLibrary.CriticalCoordinate LeanLibrary.RayLink

theorem scale_small (hc : ‖c‖ ≤ 3/10) : ‖scaledParameter c‖ ≤ 3/10 := by
  rw [scaledParameter,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (basin_range c).1]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (basin_range c).1.le
    (basin_range c).2)).trans hc

theorem series_bound (hc : ‖c‖ ≤ 3/10) (hg : HighSeries c g) : ∀ z ∈ unitBall, ‖g z‖ ≤ 13/10 := by
  have step {C D : ℝ} (hb : ∀ z ∈ unitBall, ‖g z‖ ≤ C) (h : C+3/10 ≤ D^2)
      (hd : 0 < D) : ∀ z ∈ unitBall, ‖g z‖ ≤ D := by
    intro z hz
    have hu := norm_sub_le (g (radiusStep c z)) (scaledParameter c*z^2)
    rw [← show g z ^ 2 = g (radiusStep c z) - scaledParameter c*z^2 from hg.equation z hz,norm_pow,norm_mul,norm_pow] at hu
    have he := (mul_le_of_le_one_right (norm_nonneg (scaledParameter c))
      (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le (n := 2))).trans (scale_small hc)
    nlinarith [hb _ (scaled_disk c hz)]
  have h₁ := step hg.bound (D := 21/10) (by norm_num) (by norm_num)
  have h₂ := step h₁ (D := 8/5) (by norm_num) (by norm_num)
  have h₃ := step h₂ (D := 69/50) (by norm_num) (by norm_num)
  exact step h₃ (by norm_num) (by norm_num)

theorem series_close (hc : ‖c‖ ≤ 3/10) (hg : HighSeries c g) (hz : z ∈ unitBall) :
    ‖g z ^ 2-1‖ ≤ 13/5*‖z‖^2 := by
  have hm : MapsTo g unitBall (closedBall (g 0) (23/10)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm,hg.normalized]
    linarith [norm_sub_le (g w) 1,series_bound hc hg w hw,norm_one (α := ℂ)]
  have hv := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg.analytic.differentiableOn hm
    (scaled_disk c hz)
  rw [hg.normalized,dist_eq_norm,dist_zero_right,step_norm] at hv
  rw [hg.equation _ hz,scaledRadicand,sub_right_comm]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_pow]
  linarith [mul_le_mul_of_nonneg_right (basin_range c).2 (sq_nonneg ‖z‖),
    mul_le_mul_of_nonneg_right (scale_small hc) (sq_nonneg ‖z‖)]

theorem positive_half (hc : ‖c‖ ≤ 3/10) (hg : HighSeries c g) (hz : ‖z‖ ≤ 1/2) :
    1/2 < (g z).re := by
  let D := closedBall (0:ℂ) (1/2)
  have hi : D ⊆ unitBall := closedBall_subset_ball (by norm_num)
  have hh : ContinuousOn (fun z => (g z).re) D :=
    Complex.continuous_re.comp_continuousOn (hg.analytic.continuousOn.mono hi)
  by_contra! h
  have hv : (1:ℝ)/2 ≤ (g 0).re := by rw [hg.normalized,one_re];norm_num
  obtain ⟨x,hx,he⟩ := (convex_closedBall (0:ℂ) (1/2)).isPreconnected.intermediate_value
    (mem_closedBall_zero_iff.mpr hz) (mem_closedBall_self (by norm_num)) hh
    (show (1:ℝ)/2 ∈ Icc (g z).re (g 0).re from ⟨h,hv⟩)
  have hs := (abs_le.mp ((abs_re_le_norm _).trans (series_close hc hg (hi hx)))).1
  change (g x).re = 1/2 at he
  rw [sub_re,one_re,sq (g x),mul_re,he] at hs
  nlinarith [norm_nonneg x,mem_closedBall_zero_iff.mp hx,sq_nonneg (g x).im]

end LeanLibrary.OrbitDirection
