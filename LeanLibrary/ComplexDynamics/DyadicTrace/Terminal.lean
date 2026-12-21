module

public import LeanLibrary.ComplexDynamics.RayWindow.Result

/-! A true dyadic external access on the selected sheet. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DyadicTrace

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

/-- The factor 1/2 in the first Green error estimate matters.
At rescaled height log 16 the image is beyond radius nine. -/
theorem at_height (hu : ‖u‖ = 1) (he : squareIter n u = -1)
    (hc : parameterRay u (LeftRay.height n) = c) (hb : ‖c‖ ≤ 1) :
    9 < ‖(quadraticMap c)^[n+1] 0‖ := by
  obtain ⟨hv,hh⟩ := dyadic_image hu he (LeftRay.height_pos n) hc
  have hp := upper_height (u := -1) (by simp) hh
  rw [← hv,LeftRay.height,mul_div_cancel₀ _ (by positivity)] at hp
  let v := (quadraticMap c)^[n+1] 0
  have hl := (abs_le.mp (GreenError.height_error 1 c v)).2
  simp only [GreenError.heightApprox,pow_one,iterate_one,GreenError.logSize,
    GreenError.logCost,show potential c v = Real.log 16 from hp] at hl
  change 9 < ‖v‖
  by_contra! h
  have hm : Real.log ((16:ℝ)^2) ≤ Real.log ((2+‖c‖)*max 1 ‖quadraticMap c v‖) := by
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)]
    norm_num
    linarith
  have hj := (Real.log_le_log_iff (by norm_num) (by positivity)).mp hm
  have hh' : ‖quadraticMap c v‖ ≤ 82 := by
    apply (norm_add_le (v^2) c).trans
    rw [norm_pow]
    nlinarith [norm_nonneg v]
  have hg := mul_le_mul (show 2+‖c‖ ≤ 3 by linarith)
    (max_le (by norm_num : (1:ℝ) ≤ 82) hh') (by positivity) (by norm_num)
  linarith

theorem terminal_size (ha : Accurate a) (hh : 9 < ‖RayWindow.image a u‖) :
    4 ≤ ‖u‖^2 := by
  have hg := norm_add_le (27/16*u^2) (1/2)
  rw [norm_mul,norm_div,norm_ofNat,norm_ofNat,norm_pow,norm_div,norm_one,norm_ofNat] at hg
  rw [RayWindow.image,norm_mul] at hh
  have hs := mul_le_mul_of_nonneg_right ha.2.2.2 (norm_nonneg (27/16*u^2+1/2))
  linarith

end LeanLibrary.DyadicTrace
