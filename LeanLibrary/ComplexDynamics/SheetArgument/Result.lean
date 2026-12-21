module

public import LeanLibrary.ComplexDynamics.SheetArgument.Patch

/-! SheetArgument — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetArgument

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

/-- The two possible directions are the adjacent dyadics, one on
each side of angle zero. On the upper arm only the negative phase
of the inward coordinate is possible. -/
theorem first_dyadic (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {K P z u σ}, RayWindow.window ⊆ interior K →
      Sheet n B K P → z ∈ RayWindow.core → 4 ≤ ‖z‖^2 →
      ‖u‖ = 1 → squareIter n u = -1 → 0 < σ →
      OuterBridge.plane n (P z) = parameterRay u σ →
      u = Complex.exp (-(Real.pi:ℂ)*I / 2^n) ∨
      (z.im < 0 ∧ u = Complex.exp ((Real.pi:ℂ)*I / 2^n)) := by
  filter_upwards [patch_direction B] with n hn
  intro K P z u σ hi hp hz hl hu hd ht he
  let F := parameterCoord ∘ (OuterBridge.plane n ∘ P)
  obtain ⟨hh,hf⟩ := hn hi hp hz hl
  change F z = branch (2^n) F z at hf
  have heq : F z = radiusPoint u σ := by
    unfold F
    rw [comp_apply,comp_apply,he,(parameter_ray_coord hu ht).2]
  have hr : ‖F z‖ = Real.exp (-σ) := by
    rw [heq,radiusPoint,norm_mul,hu,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hne := norm_pos_iff.mp (by rw [hr];positivity : 0 < ‖F z‖)
  have hpow : F z^(2^n) = -(‖F z‖:ℂ)^(2^n) := by
    unfold squareIter at hd
    rw [hr,heq,radiusPoint,mul_pow,hd,neg_one_mul]
  have huv : u = Complex.exp (lift (2^n) F z * I / (2:ℂ)^n) := by
    unfold branch at hf
    rw [hr,mul_comm,heq,radiusPoint] at hf
    push_cast at hf
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) hf
  rcases at_minus hh hne hpow with h|h
  · left
    rw [huv,h,ofReal_neg]
  refine Or.inr ⟨?_,by rw [huv,h]⟩
  by_contra! h'
  have ha := arg_nonneg_iff.mpr h'
  have hb := (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hh))).2
  change (F z ^ (2^n)*z^2).arg < _ at hb
  unfold lift at h
  linarith [Real.pi_pos]

end LeanLibrary.SheetArgument
