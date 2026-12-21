module

public import LeanLibrary.ComplexDynamics.SheetArgument.Phase

/-! SheetArgument — Lift. -/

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

def branch (m : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ‖F z‖ * Complex.exp ((lift m F z * I) / (m:ℂ))

theorem lifted {m : ℕ} (hm : 0 < m) (hs : IsPreconnected D)
    (hf : ContinuousOn F D) (hn : ∀ z ∈ D, F z ≠ 0)
    (hd : D ⊆ slitPlane) (hp : ∀ z ∈ D, 0 < (F z ^ m * z^2).re)
    (hy : y ∈ D) (hr : 0 ≤ y.re) (ha : F y = (‖F y‖:ℂ)) :
    EqOn F (branch m F) D := by
  have hc : ContinuousOn (lift m F) D := by
    have hu : ContinuousOn (fun z => F z ^ m * z^2) D :=
      (hf.pow m).mul (continuousOn_id.pow 2)
    intro z hz
    exact ((Complex.continuousAt_arg (mem_slitPlane_iff.mpr (Or.inl (hp z hz)))).comp_continuousWithinAt (f := fun z => F z ^ m * z^2)
      (hu z hz)).sub ((continuousWithinAt_const).mul
        (Complex.continuousAt_arg (hd hz)).continuousWithinAt)
  have he : ContinuousOn (branch m F) D := by
    unfold branch
    fun_prop
  refine match_roots hm hs hf he ?_ ?_ hy ?_
  · intro z hz
    exact mul_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn _ hz))) (Complex.exp_ne_zero _)
  · intro z hz
    rw [branch,mul_pow,← Complex.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne' : (m:ℂ) ≠ 0)]
    exact (lift_eq (slitPlane_ne_zero (hd hz))).symm
  · rw [branch,anchor (hp _ hy) hr (hn _ hy) ha]
    simpa using ha

end LeanLibrary.SheetArgument
