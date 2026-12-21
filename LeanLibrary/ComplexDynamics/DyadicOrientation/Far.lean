module

public import LeanLibrary.ComplexDynamics.SheetArgument.Result

/-! Orientation of parameter rays and the first dyadic access. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DyadicOrientation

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

open LeanLibrary.RealCoordinate

open LeanLibrary.SheetArgument LeanLibrary.ParameterInfinity LeanLibrary.ExternalContraction

/-- A parameter ray with inward coordinate in the upper half-plane
is in the lower half-plane for large potential. -/
theorem ray_far (hu : ‖u‖ = 1) (hi : 0 < u.im) :
    ∃ t : ℝ, 0 < t ∧ (parameterRay u t).im < 0 := by
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
      (gt_mem_nhds (show (0:ℝ) < min (1/32) (u.im/8) by positivity)))).exists
  obtain ⟨hl,hh⟩ := lt_min_iff.mp ht'
  let c := parameterRay u (2*t)
  obtain ⟨hc,he⟩ := parameter_ray_coord hu (show 0 < 2*t by positivity)
  have he' : ‖criticalCoord c‖ = Real.exp (-t) := by
    have hm := critical_height c
    have hr : parameterHeight c = 2*t := parameter_ray_height hu (by positivity)
    rw [critical_radius hc,basinRadius,show potential c 0 = t by linarith [hm.1]]
  have ha := normalization_error hc (mem_ball_zero_iff.mpr (he'.trans_lt hl))
  change ‖c * parameterCoord c - 1‖ ≤ 8*‖criticalCoord c‖ at ha
  have hd : ‖(c * parameterCoord c - 1) * conj u‖ < u.im := by
    rw [norm_mul,norm_conj,hu,mul_one]
    rw [he'] at ha
    linarith
  have hb := (abs_lt.mp ((abs_im_le_norm _).trans_lt hd)).2
  have hs : u * conj u = 1 := by rw [mul_conj,← Complex.sq_norm,hu];norm_num
  have h : (c * parameterCoord c - 1) * conj u =
      c * (Real.exp (-(2*t)):ℂ) - conj u := by
    rw [show parameterCoord c = radiusPoint u (2*t) from he,radiusPoint,sub_mul,one_mul,
      mul_assoc,mul_right_comm u,hs,one_mul]
  rw [h,sub_im,im_mul_ofReal,conj_im] at hb
  refine ⟨2*t,by positivity,?_⟩
  exact neg_of_mul_neg_left (show c.im * Real.exp (-(2*t)) < 0 by linarith) (Real.exp_pos _).le

end LeanLibrary.DyadicOrientation
