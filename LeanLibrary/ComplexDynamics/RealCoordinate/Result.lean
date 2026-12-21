module

public import LeanLibrary.ComplexDynamics.OrbitDirection.Result
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! The real anchor for lifting a parameter angle. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RealCoordinate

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

open LeanLibrary.OrbitDirection LeanLibrary.ParameterContinuity

theorem mirror_disk (hz : z ∈ unitBall) : conj z ∈ unitBall := by
  simpa [unitBall,mem_ball_zero_iff] using hz

theorem reflected (hr : c.im = 0) (hg : HighSeries c g) :
    HighSeries c (conj ∘ g ∘ conj) := by
  refine ⟨DifferentiableOn.analyticOnNhd ?_ isOpen_ball,by simp [hg.normalized],?_,?_⟩
  · intro z hz
    have hh := (hg.analytic _ (mirror_disk hz)).differentiableAt.conj_conj
    rw [starRingEnd_self_apply] at hh
    exact hh.differentiableWithinAt
  · intro z hz
    simpa using hg.bound _ (mirror_disk hz)
  · intro z hz
    have hh := congrArg (conj : ℂ → ℂ) (hg.equation _ (mirror_disk hz))
    simpa [scaledRadicand,radiusStep,scaledParameter,conj_eq_iff_im.mpr hr] using hh

theorem real_coord (hc : c ∈ escapingParameters) (hr : c.im = 0) :
    (parameterCoord c).im = 0 := by
  obtain ⟨hz,he⟩ := critical_data hc
  have hh : conj (criticalCoord c) = criticalCoord c := by
    refine critical_unique ⟨mirror_disk hz.1,by simpa using hz.2⟩ ?_
    have h := high_unique (reflected hr (basin_series c)) (basin_series c) (mirror_disk hz.1)
    simp only [Function.comp_apply,starRingEnd_self_apply] at h
    rw [highPoint,← h,← conj_ofReal (basinRadius c),← map_mul,← map_div₀]
    exact (congrArg (conj : ℂ → ℂ) he).trans (conj_eq_iff_im.mpr hr)
  exact conj_eq_iff_im.mp (by rw [parameterCoord,map_mul,conj_ofReal,hh])

theorem positive_coord (hc : c ∈ escapingParameters) (hr : c.im = 0) (hp : 0 < c.re) :
    parameterCoord c = (‖parameterCoord c‖ : ℂ) := by
  have h := real_coord hc hr
  have hn := abs_re_eq_norm.mpr h
  have ht : potential c 0 < parameterHeight c := by
    have hv := mem_ball_zero_iff.mp (parameter_maps hc).1
    rw [parameter_modulus hc,Real.exp_lt_one_iff] at hv
    linarith [(critical_height c).1]
  rcases le_total 0 (parameterCoord c).re with ha|ha
  · rw [← hn,abs_of_nonneg ha]
    exact (conj_eq_iff_re.mp (conj_eq_iff_im.mpr h)).symm
  have he : parameterCoord c = radiusPoint (-1) (parameterHeight c) := by
    rw [radiusPoint,← parameter_modulus hc,← hn,abs_of_nonpos ha,ofReal_neg,neg_one_mul,neg_neg]
    exact (conj_eq_iff_re.mp (conj_eq_iff_im.mpr h)).symm
  have hl := (LeftRay.left ht).1
  rw [upper_critical hc he] at hl
  exact False.elim (hp.not_ge hl)

end LeanLibrary.RealCoordinate
