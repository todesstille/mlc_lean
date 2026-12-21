module

public import LeanLibrary.ComplexDynamics.CenterSegment.Component

/-! CenterSegment — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CenterSegment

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

open LeanLibrary.CenterRadius
variable {d : ℕ → ℕ} {γ : ℝ → ℂ}

theorem arm_inside :
    ∃ ε > 0, ∀ᶠ n : ℕ in atTop,
    ∀ {D : Set ℂ}, RationalAttachments.Step 1 (n+1) mainCardioid
      (MarkedCenter.entry n) (D,param (root n)) →
    (∃! t : ℂ, ‖t+1‖ ≤ 1/Real.pi ∧ picture n t = -8/27) →
    ∀ {γ B}, Arc n B γ → ‖γ centerMark+1‖ ≤ 1/Real.pi →
    ∀ x ∈ interval, |x-centerMark| < ε → OuterBridge.plane n (γ x) ∈ D := by
  obtain ⟨ρ,hρ,hh⟩ := near_center
  have hc : ContinuousAt (fun x : ℝ => axis x ^ 2) centerMark := (axis_cont.pow 2).continuousAt
  obtain ⟨ε,hε,he⟩ := Metric.continuousAt_iff.mp hc ρ hρ
  refine ⟨ε,hε,?_⟩
  filter_upwards [hh] with n hn
  intro D hd hu γ B hγ h₀ x hx hε'
  have ha : uIcc centerMark x ⊆ interval := uIcc_subset_Icc marked.1 hx
  have hb (y : ℝ) (hy : y ∈ interval) : picture n (γ y) = axis y ^ 2 := by
    rw [axis_square]
    exact hγ.equation y hy
  have hs := isPreconnected_uIcc.image γ (hγ.continuous.mono ha)
  apply hn hd hu hs _ (mem_image_of_mem γ left_mem_uIcc) h₀
    ((hb _ marked.1).trans marks_sq.1) _ (mem_image_of_mem γ right_mem_uIcc)
  rintro _ ⟨y,hy,rfl⟩
  rw [hb _ (ha hy),← marks_sq.1,← dist_eq_norm]
  apply he
  rw [Real.dist_eq,abs_lt]
  rcases mem_uIcc.mp hy with h|h <;> constructor <;> linarith [(abs_lt.mp hε').1,(abs_lt.mp hε').2]

end LeanLibrary.CenterSegment
