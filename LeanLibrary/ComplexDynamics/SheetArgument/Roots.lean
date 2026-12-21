module

public import LeanLibrary.ComplexDynamics.RealCoordinate.Result

/-! Removing the integral ambiguity on a connected outer patch. -/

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

/-- Two continuous choices of an m-th root agree everywhere once
they agree at one point of a connected set avoiding zero. -/
theorem match_roots {m : ℕ} (hm : 0 < m) (hs : IsPreconnected D)
    (hf : ContinuousOn F D) (hg : ContinuousOn g D)
    (hn : ∀ z ∈ D, g z ≠ 0) (he : ∀ z ∈ D, F z^m = g z^m)
    (hy : y ∈ D) (heq : F y = g y) : EqOn F g D := by
  let f := fun z => F z / g z
  have hc : ContinuousOn f D := hf.div hg hn
  have hfin : (f '' D).Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hm (1:ℂ))).subset ?_
    rintro _ ⟨x,hx,rfl⟩
    simp [Polynomial.IsRoot,f,div_pow,he x hx,pow_ne_zero m (hn _ hx)]
  have hh := (hs.image _ hc).isDiscrete_iff_subsingleton.mp hfin.isDiscrete
  intro z hz
  have h : f z = f y := hh (mem_image_of_mem f hz) (mem_image_of_mem f hy)
  unfold f at h
  rw [heq,div_self (hn _ hy)] at h
  exact (div_eq_one_iff_eq (hn _ hz)).mp h

def lift (m : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  (F z ^ m * z^2).arg - 2*z.arg

theorem lift_eq {m : ℕ} (hz : z ≠ 0) :
    (‖F z‖ : ℂ)^m * Complex.exp (lift m F z * I) = F z^m := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hz)
  have he := norm_mul_exp_arg_mul_I (F z ^ m * z^2)
  rw [norm_mul,norm_pow,norm_pow,ofReal_mul,ofReal_pow,ofReal_pow] at he
  calc
    _ = (‖F z‖ : ℂ)^m * Complex.exp (lift m F z * I) *
          ((‖z‖ : ℂ)*Complex.exp (z.arg*I))^2 := by rw [norm_mul_exp_arg_mul_I]
    _ = _ := by
      rw [mul_pow,← Complex.exp_nat_mul,show ∀ x y a b : ℂ, x*a*(y*b) = x*y*(a*b) by intros;ring,
        ← Complex.exp_add]
      convert he using 3
      unfold lift
      push_cast
      ring

end LeanLibrary.SheetArgument
