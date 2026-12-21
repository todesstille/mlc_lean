module

public import LeanLibrary.ComplexDynamics.CenterSegment.Inverse

/-! CenterSegment — Component. -/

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

theorem expanded_margin (hz : ‖z+1‖ ≤ 1/Real.pi+1/100) : 14/5 < z.im+Real.pi := by
  have hh := (abs_im_le_norm (z+1)).trans hz
  rw [add_im,one_im,add_zero] at hh
  have hu : 1/Real.pi < 8/25 := by rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)];linarith [Real.pi_gt_d2]
  linarith [(abs_le.mp hh).1,Real.pi_gt_d2]

/-- Every connected part of the near-center set through the contact
disk stays small, even if the global inverse image has other sheets. -/
theorem center_component (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ n : ℕ in atTop,
    ∀ {S : Set ℂ}, IsPreconnected S → ∀ t ∈ S, ‖t+1‖ ≤ 1/Real.pi →
    (∀ z ∈ S, ‖picture n z-(-8/27)‖ < ρ) → ∀ s ∈ S, ‖s-t‖ < ε := by
  let r := min ε (1/100)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨ρ,hρ,hh⟩ := high_inverse (isCompact_closedBall (-1:ℂ) (1/Real.pi+1/100))
    (fun z hz => expanded_margin (by rwa [mem_closedBall,dist_eq_norm,sub_neg_eq_add] at hz)) hr
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hh] with n hn
  intro S hS t ht h₀ hf s hs
  by_contra! h
  have hc : ContinuousOn (fun z : ℂ => ‖z-t‖) S := by fun_prop
  obtain ⟨z,hz,he⟩ := hS.intermediate_value ht hs hc
    (show r ∈ Icc ‖t-t‖ ‖s-t‖ from ⟨by simpa using hr.le,(min_le_left ..).trans h⟩)
  change ‖z-t‖ = r at he
  have h₁ := norm_add_le (z-t) (t+1)
  rw [← add_assoc,sub_add_cancel,he] at h₁
  apply (hn z _ t _ (hf z hz) (hf t ht)).ne he
  · rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add]
    linarith [show r ≤ 1/100 from min_le_right ..]
  · rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add]
    linarith

theorem near_center :
    ∃ ρ > 0, ∀ᶠ n : ℕ in atTop,
    ∀ {D : Set ℂ}, RationalAttachments.Step 1 (n+1) mainCardioid
      (MarkedCenter.entry n) (D,param (root n)) →
    (∃! t : ℂ, ‖t+1‖ ≤ 1/Real.pi ∧ picture n t = -8/27) →
    ∀ {S : Set ℂ}, IsPreconnected S → ∀ t ∈ S, ‖t+1‖ ≤ 1/Real.pi →
    picture n t = -8/27 → (∀ z ∈ S, ‖picture n z-(-8/27)‖ < ρ) →
    MapsTo (OuterBridge.plane n) S D := by
  obtain ⟨ε,hε,he⟩ := phase_radius
  obtain ⟨ρ,hρ,hh⟩ := center_component hε
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [he,hh] with n hn hm
  intro D hd hu S hs t ht hv hp hf z hz
  exact hn hd hu t hv hp z (hm hs t ht hv hf z hz)

end LeanLibrary.CenterSegment
