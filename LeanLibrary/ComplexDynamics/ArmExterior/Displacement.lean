module

public import LeanLibrary.ComplexDynamics.ArmExterior.Test

/-! ArmExterior — Displacement. -/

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

/-- With any fixed positive margin past the preperiodic mark,
all phases on either arm escape with bounded excess time. -/
theorem exterior_arm (B : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {γ}, Arc n B γ →
      ∀ x ∈ interval, tipMark+ε ≤ x →
      OuterBridge.plane n (γ x) ∉ mandelbrotSet ∧
        ∃ j ≤ J, 2 < ‖(quadraticMap (OuterBridge.plane n (γ x)))^[j+(n+1)] 0‖ := by
  let V := (fun x : ℝ => axis x ^ 2) '' Icc (tipMark+ε) 2
  have hc : IsCompact V := isCompact_Icc.image (axis_cont.pow 2)
  have he : ∀ z ∈ V, ∃ j : ℕ, 2 < ‖(quadraticMap (param 0))^[j] (MirrorLine.target z)‖ := by
    rintro _ ⟨x,hx,rfl⟩
    exact beyond_tip ((lt_add_of_pos_right _ hε).trans_le hx.1)
  obtain ⟨J,hJ⟩ := escape_test B hc.isClosed he
  refine ⟨J,?_⟩
  filter_upwards [hJ] with n hn
  intro γ hγ x hx ht
  have hi : picture n (γ x) ∈ V :=
    ⟨x,⟨ht,hx.2⟩,(axis_square x).trans (hγ.equation x hx).symm⟩
  obtain ⟨j,hj,h⟩ := hn _ (hγ.bounded x hx) hi
  refine ⟨?_,j,hj,h⟩
  intro hm
  have hu := stays (a := angle n (γ x)) hm n j
  rw [iterate_add_apply,iterate_succ_apply,show quadraticMap (param (angle n (γ x))) 0 =
    param (angle n (γ x)) by simp [quadraticMap],← start_shot] at h
  exact not_lt.mpr hu h

/-- All solutions with nonpositive real part in the picture stay a
fixed distance away from the meridian, regardless of the itinerary. -/
theorem negative_gap (B : ℝ) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, ‖t‖ ≤ B →
      (picture n t).re ≤ 0 → δ < |t.im + Real.pi| := by
  by_contra hb
  have hh (k : ℕ) : ∃ n ≥ k, ∃ t : ℂ, ‖t‖ ≤ B ∧ (picture n t).re ≤ 0 ∧
      |t.im + Real.pi| ≤ 1/((k:ℝ)+1) := by
    by_contra! h
    exact hb ⟨1/((k:ℝ)+1),by positivity,eventually_atTop.mpr ⟨k,h⟩⟩
  choose d hd U hu h₁ h₂ using hh
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hD : Tendsto d (L : Filter ℕ) atTop :=
    (tendsto_atTop_mono hd tendsto_id).mono_left hl
  obtain ⟨z,_,ht⟩ := compact_limit (U := U) (isCompact_closedBall (0:ℂ) B) L
    (fun k => mem_closedBall_zero_iff.mpr (hu k))
  have h₀ : Tendsto (fun n => (U n).im) atTop (𝓝 (-Real.pi)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    simpa only [Real.norm_eq_abs,sub_neg_eq_add] using h₂ n
  have he := tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp ht)
    (h₀.mono_left hl)
  have hf := le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (moving_picture hD ht))
    (Eventually.of_forall h₁)
  exact (MirrorLine.positive (L := L.map d) (by rw [Ultrafilter.coe_map];exact hD) he 0).not_ge hf

end LeanLibrary.ArmExterior
