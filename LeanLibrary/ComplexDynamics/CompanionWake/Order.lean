module

public import LeanLibrary.ComplexDynamics.CompanionWake.Gap

/-! CompanionWake — Order. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CompanionWake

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

open LeanLibrary.DyadicOrientation LeanLibrary.PrimaryArc LeanLibrary.PrimaryWake LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.PeriodicSpacing LeanLibrary.MinimumArc
open LeanLibrary.PrimaryComponent LeanLibrary.PrimaryFourRays LeanLibrary.UnitFractionOrbit LeanLibrary.GapParameters

/-- The dyadic of order n+1 falls strictly inside the wake of period
n+2, just below the larger characteristic angle. -/
theorem dyadic_gap (n : ℕ) :
    DyadicOrientation.firstDirection n ∈ gapArc (firstAngle (n+2)) (2*firstAngle (n+2)) := by
  refine ⟨1/2^(n+1),?_,?_⟩
  · have hh : (1:ℝ) < 2^(n+1) := one_lt_pow₀ (by norm_num) (by omega)
    have h : (0:ℝ) < 2^(n+2) - 1 := by rw [pow_succ _ (n+1)];linarith
    unfold firstAngle
    constructor
    · rw [div_lt_div_iff₀ h (by positivity),pow_succ _ (n+1)]
      linarith
    rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) h,pow_succ _ (n+1)]
    linarith
  · unfold DynamicalRays.direction DyadicOrientation.firstDirection
    congr 1
    push_cast
    rw [pow_succ]
    field_simp

theorem marked_side (ha : Access n H w (DyadicOrientation.firstDirection n))
    (hm : H w ∈ mandelbrotSet) :
    H w ∈ closedWake (firstAngle (n+2)) (2*firstAngle (n+2))
      (cardioidParam (primaryMultiplier (n+2))) :=
  gap_lands_in_wake (data (by omega : 1 < (n+1)+1)) hm ha.lands (dyadic_gap n)

theorem other_side {a b : ℝ} (ha : Access n H w (DyadicOrientation.firstDirection n))
    (hm : H w ∈ mandelbrotSet) (hw : WakeData a b p c)
    (hc : c ∈ closure mainCardioid) (he : c ≠ cardioidParam (primaryMultiplier (n+2))) :
    H w ∉ closure (WakeBoundary.openWake a b c) := by
  have hd := data (by omega : 1 < (n+1)+1)
  have hn := (primitive_primary (by omega : 1 < n+2)).norm'_eq_one (by omega)
  have hh := NestedWakes.wakes_separate hw hd he
    (wake_misses_cardioid hw (cardioid_boundary hn cardioid_image))
    (wake_misses_cardioid hd hc)
  exact fun h => Set.disjoint_left.mp hh h (marked_side ha hm).2

end LeanLibrary.CompanionWake
