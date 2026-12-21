module

public import LeanLibrary.ComplexDynamics.CompanionWake.Trace

/-! CompanionWake — Result. -/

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

/-- The selected ray lands inside the open wake of period n+2.
All other primary *closed limbs* miss the entire connecting continuum. -/
theorem labelled_link :
    ∃ B > 0, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (K : Set ℂ) (P : ℂ → ℂ) (w : ℂ) (E : Set ℂ), Sheet n B K P ∧ RayWindow.window ⊆ interior K ∧ w ∈ K ∧
      let H := OuterBridge.plane n ∘ P
      let u := DyadicOrientation.firstDirection n
      let b := primaryMultiplier (n+2)
      0 < (H w).im ∧ Access n H w u ∧
      Companion (angle n (P w)) n ∧ Landing (angle n (P tip)) n ∧
      c ≤ (n:ℝ)^4 * dist (H w) (H tip) ∧ (n:ℝ)^4 * dist (H w) (H tip) ≤ C ∧
      IsCompact E ∧ IsPreconnected E ∧ Trace n u (H w) ⊆ E ∧ E ⊆ H '' K ∧
      E ∩ mandelbrotSet = {H w} ∧ (∃ y ∈ E, y.im = 0 ∧ 1/4 < y.re) ∧
      (∀ x ∈ E, ∀ y ∈ E, (n:ℝ)^3 * dist x y ≤ 84*B) ∧
      Trace n u (H w) ⊆ WakeBoundary.openWake (firstAngle (n+2)) (2*firstAngle (n+2)) (cardioidParam b) ∧
      ∀ {α β p r}, WakeData α β p r → r ∈ closure mainCardioid → r ≠ cardioidParam b →
        Disjoint E (closedWake α β r) := by
  obtain ⟨B,hB,c,hc,C,hC,h⟩ := first_link
  refine ⟨B,hB,c,hc,C,hC,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨K,P,w,E,hp,hi,hw,hu,ha,hf,hg,h₁,h₂,hk,hl,ht,hv,he,hx,hs⟩ := hn
  refine ⟨K,P,w,E,hp,hi,hw,hu,ha,hf,hg,h₁,h₂,hk,hl,ht,hv,he,hx,hs,
    interior_landing ha hf rfl,?_⟩
  intro α β p r hd hr hn
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have hg' := (show x ∈ E ∩ mandelbrotSet from ⟨hx,hx'.1⟩)
  rw [he,mem_singleton_iff] at hg'
  subst x
  exact other_side ha hf.1 hd hr hn hx'.2

end LeanLibrary.CompanionWake
