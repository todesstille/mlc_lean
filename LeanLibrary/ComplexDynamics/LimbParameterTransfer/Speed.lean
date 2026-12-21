module

public import LeanLibrary.ComplexDynamics.SignedPrimarySize.Result

/-! Full closed limbs in the parameter plane from two rotation diameter bounds. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LimbParameterTransfer

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport

open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.BasinTransit
open LeanLibrary.RealPassage LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit
open LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion
variable {d r : ℕ → ℕ} {u v : ℕ → ℂ} {w t s z : ℂ} {j : ℕ}

open LeanLibrary.MiddleIterates LeanLibrary.TransitWindow LeanLibrary.BottcherWindow LeanLibrary.HighPotential LeanLibrary.JuliaPassage

variable {d : ℕ → ℕ} {u : ℕ → ℂ} {ρ α : ℕ → ℝ} {t : ℂ}

open LeanLibrary.SmallAngularAccess LeanLibrary.LavaursCapture LeanLibrary.ExitAngle LeanLibrary.FirstExitChart

variable {q l : ℕ → ℕ} {m : ℕ}

open LeanLibrary.TransitFlip LeanLibrary.CuspChart LeanLibrary.JuliaLevels LeanLibrary.PathLimits LeanLibrary.LavaursBoundary

open LeanLibrary.PhaseTargets LeanLibrary.CuspMirror LeanLibrary.MirrorLine
open LeanLibrary.LogarithmicRotation LeanLibrary.PrimaryExitLimit
open LeanLibrary.HyperbolicComponents
open scoped ComplexConjugate
variable {B a : ℝ} {D p n : ℕ}
open LeanLibrary.CriticalShot LeanLibrary.LiftedFamily


open LeanLibrary.RotationSheets LeanLibrary.LimbSheets LeanLibrary.TowerBarrier
open LeanLibrary.RationalSatelliteChains LeanLibrary.RotationTree LeanLibrary.SatelliteTower
open LeanLibrary.PrimaryCubicUpper LeanLibrary.RotationInverse
variable {x y : ℂ} {V : Set ℂ}

open LeanLibrary.PrimaryRotationSize

open LeanLibrary.FixedDepth LeanLibrary.HighTypeLimb LeanLibrary.RationalAttachments
variable {θ : ℚ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}

open LeanLibrary.SignedPrimarySize

open LeanLibrary.SignedPrimarySize LeanLibrary.Tuning LeanLibrary.SatelliteNesting
variable {E : (i : ℕ) → LevelSector (chainPeriod ang) mH ang roots i}
variable {c e : ℂ} {C : ℝ} {S : Set ℂ} {R : ℝ}

theorem exponential (hx : ‖turn x‖ ≤ 4) (hy : ‖turn y‖ ≤ 4) :
    ‖turn x - turn y‖ ≤ 36 * dist x y := by
  let U := {z : ℂ | z.re ≤ Real.log 4}
  have hh (t : ℂ) : kappa*t ∈ U ↔ ‖turn t‖ ≤ 4 := by
    change (kappa*t).re ≤ Real.log 4 ↔ _
    rw [turn,norm_exp,Real.le_log_iff_exp_le (by norm_num)]
  have he : Convex ℝ U := convex_halfSpace_le reLm.isLinear _
  have hb (z : ℂ) (hz : z ∈ U) : ‖cexp z‖ ≤ 4 := by
    rw [norm_exp,← Real.le_log_iff_exp_le (by norm_num)]
    exact hz
  have hc := he.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt) hb ((hh y).mpr hy) ((hh x).mpr hx)
  rw [← mul_sub,norm_mul,← dist_eq_norm x y,← mul_assoc] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (by linarith [kappa_size.2.1]) dist_nonneg)

theorem external (h : param x ∈ RotationSheets.outside) : ‖turn x‖ ≤ 4 := by
  obtain ⟨s,hs,hh⟩ := two_choices x
  rw [← hh]
  exact LimbTransfer.branch_upper h hs

theorem same_size (h : param x = param y) : ‖turn x-1‖ = ‖turn y-1‖ := by
  have e : (turn x-1)^2 = (turn y-1)^2 := by
    unfold param CardioidPortrait.cardioidParam at h
    linear_combination -4*h
  have hg := congrArg norm e
  rw [norm_pow,norm_pow] at hg
  nlinarith [norm_nonneg (turn x-1),norm_nonneg (turn y-1)]

theorem speed_bound (hx : ‖turn x‖ ≤ 4) (hy : ‖turn y‖ ≤ 4)
    (hu : ‖turn x-1‖ ≤ R) (hv : ‖turn y-1‖ ≤ R) :
    dist (param x) (param y) ≤ 18*R * dist x y := by
  have hh : param x - param y = -(turn x-turn y)*((turn x-1)+(turn y-1))/4 := by
    unfold param CardioidPortrait.cardioidParam
    ring
  rw [dist_eq_norm,hh,norm_div,norm_mul,norm_neg]
  norm_num
  have hv' := (norm_add_le _ _).trans (add_le_add hu hv)
  have he := mul_le_mul (exponential hx hy) hv' (norm_nonneg _) (by positivity)
  linarith

theorem image {a b : ℝ} {k : ℕ} (hw : WakeData a b k (param x))
    (ht : AtMostTwo (mandelbrotSet \ {param x})) (h : BoundedLimb x V) :
    x ∈ closure V ∧ param '' (insert x V) = closedWake a b (param x) := by
  obtain ⟨_,D,_,hu,hx,he,_⟩ := LimbSheets.classify hw ht
  rw [hu V h]
  refine ⟨hx,?_⟩
  rw [wake_formula hw,Set.image_insert_eq,he]
  rfl

end LeanLibrary.LimbParameterTransfer
