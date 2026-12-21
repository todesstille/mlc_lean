module

public import LeanLibrary.ComplexDynamics.CompanionWake.Order

/-! CompanionWake — Trace. -/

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

theorem no_circle (hf : Companion a n) (hb : ‖b‖ = 1) : param a ≠ cardioidParam b := by
  have he := hf.2.2.2.1
  have hi : IsIntegral ℤ (param a) := by
    refine integral_of_repetition (Polynomial.X : Polynomial ℤ) (by simp)
      (Polynomial.aeval_X (param a)) (show n+1 < n+2 by omega) ?_
    have h : ∀ k, (quadraticMap (param a))^[k] (param a) =
        (quadraticMap (param a))^[k+1] 0 := by
      intro k
      rw [iterate_succ_apply,show quadraticMap (param a) 0 = param a by simp [quadraticMap]]
    rw [h,h,iterate_succ_apply' _ (n+2),he]
    exact hf.2.1
  intro h
  rw [h] at hi
  obtain ⟨hl,hd⟩ := PrimaryRayPeriod.cardioid_fixed b
  have hm := integral_not_neutral hi (show 0 < 1 by omega)
    (show IsPeriodicPt (quadraticMap (cardioidParam b)) 1 (b/2) by
      rw [IsPeriodicPt,iterate_one];exact hl)
  apply hm
  simpa [value,hd] using hb

theorem interior_landing (ha : Access n H w (DyadicOrientation.firstDirection n))
    (hf : Companion a n) (he : H w = param a) :
    Trace n (DyadicOrientation.firstDirection n) (H w) ⊆
      WakeBoundary.openWake (firstAngle (n+2)) (2*firstAngle (n+2))
        (cardioidParam (primaryMultiplier (n+2))) := by
  have hd := data (by omega : 1 < (n+1)+1)
  rintro z (h|⟨t,ht,rfl⟩)
  · have hh := marked_side ha (he.symm ▸ hf.1)
    rw [wake_formula hd] at hh
    rw [mem_singleton_iff.mp h]
    exact (hh.resolve_left (by
      rw [he];exact no_circle hf ((primitive_primary (by omega)).norm'_eq_one (by omega)))).2
  obtain ⟨d,x,g,hg,hd'⟩ := hd.witness
  rw [WakeBoundary.wake_identification hg hd' hd.left hd.right]
  exact GapComponent.whole_window hg hd' ⟨_,dyadic_gap n,t,ht.1,rfl⟩

end LeanLibrary.CompanionWake
