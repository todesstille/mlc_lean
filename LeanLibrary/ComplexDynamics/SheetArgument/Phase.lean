module

public import LeanLibrary.ComplexDynamics.SheetArgument.Roots

/-! SheetArgument — Phase. -/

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

theorem unique_phase {a b : ℝ} (hl : -(2*Real.pi) < a-b) (hu : a-b < 2*Real.pi)
    (he : Complex.exp (a*I) = Complex.exp (b*I)) : a = b := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hh := congrArg Complex.im hk
  simp at hh
  rcases lt_trichotomy k 0 with h|h|h
  · have hm : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [Real.pi_pos]
  · simpa [h] using hh
  · have hm : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [Real.pi_pos]

theorem anchor {m : ℕ} (h : 0 < (F y ^ m * y^2).re)
    (hy : 0 ≤ y.re) (hn : F y ≠ 0) (ha : F y = (‖F y‖:ℂ)) :
    lift m F y = 0 := by
  have hh := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  have hk := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hy)
  have he := lift_eq (F := F) (m := m) (z := y) (by intro h';rw [h'] at h;simp at h)
  apply unique_phase
  · unfold lift;linarith [Real.pi_pos]
  · unfold lift;linarith [Real.pi_pos]
  rw [ofReal_zero,zero_mul,Complex.exp_zero]
  apply mul_left_cancel₀ (pow_ne_zero m hn)
  rw [mul_one]
  nth_rw 1 [ha]
  exact he

theorem at_minus {m : ℕ} (h : 0 < (F z ^ m * z^2).re)
    (hn : F z ≠ 0) (ha : F z^m = -(‖F z‖:ℂ)^m) :
    lift m F z = -Real.pi ∨ lift m F z = Real.pi := by
  have hh := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  have hk := abs_le.mp (abs_arg_le_pi z)
  have he : Complex.exp (lift m F z * I) = -1 := by
    have hu := lift_eq (F := F) (m := m) (z := z) (by intro h';rw [h'] at h;simp at h)
    apply mul_left_cancel₀ (pow_ne_zero m (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)))
    rw [hu,ha,mul_neg_one]
  rcases le_total 0 z.arg with h'|h'
  · left
    apply unique_phase
    · unfold lift;linarith [Real.pi_pos]
    · unfold lift;linarith [Real.pi_pos]
    rw [he,ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg_one]
  right
  apply unique_phase
  · unfold lift;linarith [Real.pi_pos]
  · unfold lift;linarith [Real.pi_pos]
  rw [he,Complex.exp_pi_mul_I]

end LeanLibrary.SheetArgument
