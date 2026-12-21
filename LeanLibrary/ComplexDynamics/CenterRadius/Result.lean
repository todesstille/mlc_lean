module

public import LeanLibrary.ComplexDynamics.CenterRadius.Tower

/-! CenterRadius — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CenterRadius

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

theorem scale_bound (hB : 2*B+1 ≤ (n:ℝ)) (ht : ‖t‖ ≤ B) :
    (n:ℂ)-t ≠ 0 ∧ ‖angle n t‖ * ((n:ℝ)+1) ≤ 2 := by
  have hh := norm_sub_norm_le (n:ℂ) t
  rw [Complex.norm_natCast] at hh
  have hp : 0 < ‖(n:ℂ)-t‖ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨norm_pos_iff.mp hp,?_⟩
  rw [angle,norm_inv,inv_mul_le_iff₀ hp]
  linarith

theorem phase_bound (hB : 2*B+1 ≤ (n:ℝ)) (ht : ‖t‖ ≤ B) (hs : ‖s‖ ≤ B) :
    ‖angle n t-angle n s‖*((n+1:ℕ):ℝ)^2 ≤ 4*‖t-s‖ := by
  obtain ⟨h₁,h₂⟩ := scale_bound hB ht
  obtain ⟨h₃,h₄⟩ := scale_bound hB hs
  rw [MeridianArc.angle_diff h₁ h₃,norm_mul,norm_mul,Nat.cast_add,Nat.cast_one]
  have h := mul_le_mul h₂ h₄ (by positivity) (by norm_num)
  convert mul_le_mul_of_nonneg_right h (norm_nonneg (t-s)) using 1 <;> ring

/-- Uniform in the lift of any solution in the contact disk once
uniqueness there is known. -/
theorem phase_radius :
    ∃ r > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ {D : Set ℂ}, RationalAttachments.Step 1 (n+1) mainCardioid
      (MarkedCenter.entry n) (D,param (root n)) →
    (∃! t : ℂ, ‖t+1‖ ≤ 1/Real.pi ∧ picture n t = -8/27) →
    ∀ t : ℂ, ‖t+1‖ ≤ 1/Real.pi → picture n t = -8/27 →
      ∀ s : ℂ, ‖s-t‖ < r → OuterBridge.plane n s ∈ D := by
  obtain ⟨K,_,c,hc,he⟩ := primary_radius
  refine ⟨min 1 (c/4),by positivity,?_⟩
  filter_upwards [entry_large K,eventually_ge_atTop 7] with n hn h₇
  intro D h hu t ht hp s hs
  have h' := h
  rw [← entry_den] at h'
  obtain ⟨g,_,hg,hg'⟩ := he hn h'
  rw [entry_cast,entry_den] at hg
  rw [entry_den] at hg'
  have hu' := hu.unique (show ‖t+1‖ ≤ 1/Real.pi ∧ picture n t = -8/27 from ⟨ht,hp⟩)
    ⟨center_phase (by omega) h hg,MarkedCenter.center_value hg⟩
  have hv : angle n t = g 0 := by rw [hu',angle,phase,sub_sub_cancel,inv_inv]
  have h₂ : ‖t‖ ≤ 2 := by
    have hh := norm_sub_le (t+1) 1
    rw [add_sub_cancel_right,norm_one] at hh
    have hπ : 1/Real.pi ≤ 1 := by rw [div_le_iff₀ Real.pi_pos];linarith [Real.pi_gt_three]
    linarith
  have h₃ : ‖s‖ ≤ 3 := by
    have hh := norm_add_le (s-t) t
    rw [sub_add_cancel] at hh
    linarith [(lt_min_iff.mp hs).1]
  apply hg'
  rw [← hv]
  exact (phase_bound (n := n) (by norm_num;exact_mod_cast h₇) h₃ (h₂.trans (by norm_num))).trans_lt
    (by linarith [(lt_min_iff.mp hs).2])

end LeanLibrary.CenterRadius
