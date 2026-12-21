module

public import LeanLibrary.ComplexDynamics.ArmExterior.Displacement

/-! ArmExterior — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ArmExterior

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

open LeanLibrary.CenterSegment

open LeanLibrary.OuterBridge

theorem arm_gap (B : ℝ) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ {γ}, Arc n B γ →
      ‖γ centerMark+1‖ ≤ 1/Real.pi → ∀ x ∈ interval, δ < (γ x).im + Real.pi := by
  obtain ⟨δ,hδ,hh⟩ := negative_gap B
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hh] with n hn
  intro γ hγ h₀
  let f (x : ℝ) := (γ x).im + Real.pi
  have hc : ContinuousOn f interval :=
    (Complex.continuous_im.comp_continuousOn hγ.continuous).add continuousOn_const
  have hv (x) (hx : x ∈ interval) : δ < |f x| := by
    apply hn _ (hγ.bounded x hx)
    rw [show picture n (γ x) = -((x:ℂ)^2) from hγ.equation x hx,← ofReal_pow,neg_re,ofReal_re]
    exact neg_nonpos.mpr (sq_nonneg _)
  intro x hx
  have hp : 0 < f x := by
    by_contra! h
    have hu : 0 < f centerMark := lt_trans (by norm_num) (HeightBarrier.margin h₀)
    obtain ⟨y,hy,he⟩ := (show IsPreconnected interval from isPreconnected_Icc).intermediate_value
      hx marked.1 hc (show 0 ∈ Icc (f x) (f centerMark) from ⟨h,hu.le⟩)
    have h' := hv y hy
    rw [he,abs_zero] at h'
    exact hδ.not_ge h'.le
  exact (hv x hx).trans_eq (abs_of_pos hp)

/-- The upper arm is labelled by its actual attachment. There is a
uniform inner segment, a positive signed offset from the meridian, and
escape uniformly beyond every positive margin past the tip. -/
theorem localized :
    ∃ ε > 0, ∃ B > 0, ∃ δ > 0, ∀ η > (0:ℝ), ∃ J : ℕ,
    ∀ᶠ n : ℕ in atTop, ∃ P D,
      let H := OuterBridge.plane n ∘ P
      Bridge n B P ∧ InjOn H targets ∧ ContinuousOn H targets ∧
      RationalAttachments.Step 1 (n+1) mainCardioid (MarkedCenter.entry n) (D,param (root n)) ∧
      (∀ x ∈ interval, δ < (P (axis x)).im+Real.pi) ∧
      (∀ x ∈ interval, |x-centerMark| < ε → H (axis x) ∈ D) ∧
      (∀ x ∈ interval, tipMark+η ≤ x → H (axis x) ∉ mandelbrotSet ∧
        ∃ j ≤ J, 2 < ‖(quadraticMap (H (axis x)))^[j+(n+1)] 0‖) := by
  obtain ⟨ε,hε,hi⟩ := arm_inside
  obtain ⟨B,hB,C,_,r,_,hh⟩ := center_identification
  obtain ⟨δ,hδ,hg⟩ := arm_gap B
  refine ⟨ε,hε,B,hB,δ,hδ,?_⟩
  intro η hη
  obtain ⟨J,hJ⟩ := exterior_arm B hη
  refine ⟨J,?_⟩
  filter_upwards [hh,hg,hJ,hi,eventually_gt_atTop 0] with n hn hm ht hu hp
  obtain ⟨P,D,g,hP,hj,hc,_,hd,he,_,hx,_⟩ := hn
  have h₀ : ‖(P ∘ axis) centerMark+1‖ ≤ 1/Real.pi := by
    rw [comp_apply,he]
    exact center_phase hp hd.attachment hd.inside
  exact ⟨P,D,hP,hj,hc,hd.attachment,hm hP.upper h₀,hu hd.attachment hx hP.upper h₀,ht hP.upper⟩

end LeanLibrary.ArmExterior
