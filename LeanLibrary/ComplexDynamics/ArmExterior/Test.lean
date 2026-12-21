module

public import LeanLibrary.ComplexDynamics.CenterSegment.Result

/-! Uniform escape and separation on the arms of a marked bridge. -/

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

/-- Every closed subset of the parabolic escape set gives a uniform
finite-time escape test on bounded sets in the phase plane. -/
theorem escape_test (B : ℝ) (hV : IsClosed V)
    (he : ∀ z ∈ V, ∃ j : ℕ, 2 < ‖(quadraticMap (param 0))^[j] (MirrorLine.target z)‖) :
    ∃ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, ‖t‖ ≤ B → picture n t ∈ V →
      ∃ j ≤ J, 2 < ‖(quadraticMap (param (angle n t)))^[j+(n+1)] 0‖ := by
  by_contra hb
  have hh (k : ℕ) : ∃ n ≥ k, ∃ t : ℂ, ‖t‖ ≤ B ∧ picture n t ∈ V ∧
      ∀ j ≤ k, ‖(quadraticMap (param (angle n t)))^[j+(n+1)] 0‖ ≤ 2 := by
    by_contra! h
    exact hb ⟨k,eventually_atTop.mpr ⟨k,h⟩⟩
  choose d hd U hu h₁ h₂ using hh
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hD : Tendsto d (L : Filter ℕ) atTop :=
    (tendsto_atTop_mono hd tendsto_id).mono_left hl
  obtain ⟨z,_,ht⟩ := compact_limit (U := U) (isCompact_closedBall (0:ℂ) B) L
    (fun k => mem_closedBall_zero_iff.mpr (hu k))
  obtain ⟨j,hj⟩ := he _ (hV.mem_of_tendsto (moving_picture hD ht) (Eventually.of_forall h₁))
  obtain ⟨k,hk,hk'⟩ := (((moving_orbit hD ht j).norm.eventually (lt_mem_nhds hj)).and
    ((eventually_ge_atTop j).filter_mono hl)).exists
  exact not_lt.mpr (h₂ k j hk') hk

theorem beyond_tip {x : ℝ} (hx : tipMark < x) :
    ∃ j : ℕ, 2 < ‖(quadraticMap (param 0))^[j] (MirrorLine.target (axis x ^ 2))‖ := by
  have hx' : 16/27 < x^2 := by
    rw [tipMark] at hx
    exact (Real.sqrt_lt (by norm_num) (by linarith [Real.sqrt_nonneg (16/27)])).mp hx
  let b := 1/2 - 27/16*x^2
  have hb : b < -1/2 := by unfold b;linarith
  let r := b^2-1/4
  have hr : 0 < r := by unfold r;nlinarith
  have hh : quadraticMap (param 0) (MirrorLine.target (axis x ^ 2)) = QuadraticShot.start 0 (-((r⁻¹:ℝ):ℂ)) := by
    rw [quadraticMap,param,cardioidParam,MirrorLine.target,axis_square,QuadraticShot.start,turn_jet.2.1,
      ofReal_inv,div_neg,neg_div,neg_neg,div_inv_eq_mul,one_pow,one_mul]
    unfold r b
    push_cast;ring
  obtain ⟨j,hj⟩ := escapes (inv_pos.mpr hr)
  exact ⟨j+1,by rwa [iterate_succ_apply,hh]⟩

end LeanLibrary.ArmExterior
