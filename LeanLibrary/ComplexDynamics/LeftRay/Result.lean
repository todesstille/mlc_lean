module

public import LeanLibrary.ComplexDynamics.LeftRay.Signs

/-! LeftRay — Result. -/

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

theorem upper_bound (hu : ‖u‖ = 1) (ht : potential c 0 < σ) (hs : σ ≤ Real.log 16) :
    ‖upperRay c u σ‖ ≤ 64 := by
  have hh := (basin_series c).bound _ (upper_input hu ht).1
  have he : (basinRadius c:ℂ) * rayInput c u σ = radiusPoint u σ := by
    rw [rayInput,mul_div_cancel₀ _ (ofReal_ne_zero.mpr (basin_range c).1.ne')]
  rw [upperRay,highPoint,he,norm_div,radiusPoint,norm_mul,hu,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_neg,div_inv_eq_mul]
  have h := Real.exp_le_exp.mpr hs
  rw [Real.exp_log (by norm_num)] at h
  exact (mul_le_mul hh h (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem dyadic_image (hu : ‖u‖ = 1) (he : squareIter n u = -1)
    (ht : 0 < σ) (hc : parameterRay u σ = c) :
    (quadraticMap c)^[n+1] 0 = upperRay c (-1) (2^n*σ) ∧ potential c 0 < 2^n*σ := by
  subst c
  obtain ⟨hl,hh⟩ := critical_on_ray hu ht
  have h := upper_iterate hu hl n
  rw [hh,he] at h
  rw [iterate_succ_apply,show quadraticMap (parameterRay u σ) 0 = parameterRay u σ by
    simp [quadraticMap]]
  exact ⟨h,hl.trans_le (le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num)))⟩

def height (n : ℕ) := Real.log 16 / (2:ℝ)^n

theorem height_pos (n : ℕ) : 0 < height n := div_pos (Real.log_pos (by norm_num)) (by positivity)

/-- Closed testing region, up to a fixed rescaled equipotential. -/
def region := {v : ℂ | v.re ≤ 0 ∧ ‖v‖ ≤ 64}

theorem image_region (hu : ‖u‖ = 1) (he : squareIter n u = -1)
    (ht : 0 < σ) (hs : σ ≤ height n) (hc : parameterRay u σ = c) :
    (quadraticMap c)^[n+1] 0 ∈ region := by
  obtain ⟨hv,hh⟩ := dyadic_image hu he ht hc
  rw [hv]
  rw [height,le_div_iff₀ (by positivity),mul_comm] at hs
  exact ⟨(left hh).1,upper_bound (by simp) hh hs⟩

theorem target_large (hu : ‖u‖ = 1) (he : squareIter n u = -1)
    (hc : parameterRay u (height n) = c) (hb : ‖c‖ ≤ 1) :
    5 < ‖(quadraticMap c)^[n+1] 0‖ := by
  obtain ⟨hv,hh⟩ := dyadic_image hu he (height_pos n) hc
  have hp := upper_height (u := -1) (by simp) hh
  rw [← hv,height,mul_div_cancel₀ _ (by positivity)] at hp
  let v := (quadraticMap c)^[n+1] 0
  have hl := (abs_le.mp (GreenError.height_error 0 c v)).2
  simp only [GreenError.heightApprox,pow_zero,one_mul,iterate_zero_apply,GreenError.logSize,
    GreenError.logCost,show potential c v = Real.log 16 from hp] at hl
  change 5 < ‖v‖
  by_contra! h
  have hm : Real.log 16 ≤ Real.log ((2+‖c‖)*max 1 ‖v‖) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith
  have hj := (Real.log_le_log_iff (by norm_num) (by positivity)).mp hm
  have hg := mul_le_mul (show 2+‖c‖ ≤ 3 by linarith)
    (show max 1 ‖v‖ ≤ 5 from max_le (by norm_num) h) (by positivity) (by norm_num)
  linarith

end LeanLibrary.LeftRay
