module

public import LeanLibrary.ComplexDynamics.CenterHistory.SelectChart

/-! CenterHistory — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CenterHistory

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

open LeanLibrary.OuterBridge

theorem selected_bridge :
    ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∃ P,
      Bridge N B P ∧ InjOn (OuterBridge.plane N ∘ P) targets ∧
        ContinuousOn (OuterBridge.plane N ∘ P) targets ∧
        OuterBridge.plane N (P (OuterBridge.lower centerMark)) =
          conj (OuterBridge.plane N (P (axis centerMark))) ∧
      ∀ t : ℂ, ‖t+1‖ ≤ 1/Real.pi → picture N t = -8/27 → t = P (axis centerMark) := by
  have ht := TransitArcs.marked.1
  obtain ⟨B,hB,h⟩ := upper_chart OuterBridge.compact targets_mem
    (Or.inl (Or.inl (mem_image_of_mem axis ht)))
    (Or.inl (Or.inr (mem_image_of_mem OuterBridge.lower ht)))
  have hl : ∀ᶠ a : ℂ in 𝓝 0, 1/2 < ‖turn a‖ :=
    turn_jet.2.2.continuousAt.norm.eventually (lt_mem_nhds (by norm_num [turn_jet.2.1]))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hl
  refine ⟨B,hB,?_⟩
  filter_upwards [h,physical B,exact_period B,angle_small B hr] with N hn hh hp ha
  obtain ⟨P,hc,hj,hc₀,he,hu'⟩ := hn
  have hb (u) (hu : u ∈ targets) := (he u hu).1
  have hm : MapsTo P targets (closedBall 0 B) := fun _ hu => mem_closedBall_zero_iff.mpr (hb _ hu)
  have he' (u) (hu : u ∈ targets) := (he u hu).2
  have ht (u) (hu : u ∈ targets) := (hr' (ha _ (hm hu)).1).le
  have hi : Injective axis := fun _ _ he => ofReal_injective (mul_right_cancel₀ I_ne_zero he)
  refine ⟨P,⟨hc,hj,hb,he',?_,?_,?_⟩,hh.1.comp hj hm,hh.2.comp hc hm,hc₀,hu'⟩
  · exact make_arc hc hj hb he' hp ht axis_cont hi
      (fun _ hx => Or.inl (Or.inl (mem_image_of_mem axis hx))) (fun _ => rfl)
  · exact make_arc hc hj hb he' hp ht axis_cont.neg (fun _ _ h => hi (neg_injective h))
      (fun _ hx => Or.inl (Or.inr (mem_image_of_mem OuterBridge.lower hx))) (fun _ => neg_sq _)
  intro x hx
  have hx' : rim x ∈ targets := Or.inr (mem_image_of_mem rim hx)
  exact radius_escape (ht _ hx') (he' _ hx') (norm_rim x)


/-- The selected upper arm hits the actual center attached to
1/(N+1), on the preferred lift. This also chooses the lower center
by conjugation. The contact disk contains no additional solutions. -/
theorem center_identification :
    ∃ B > 0, ∃ C > 0, ∃ ε > 0, ∀ᶠ N : ℕ in atTop, ∃ P D g,
      let H := OuterBridge.plane N ∘ P
      Bridge N B P ∧ InjOn H targets ∧ ContinuousOn H targets ∧
      H (OuterBridge.lower centerMark) = conj (H (axis centerMark)) ∧
      Located N D 0 C ε g ∧
      P (axis centerMark) = phase N g 0 ∧
      H (axis centerMark) ∈ D ∧
      (∃! t : ℂ, ‖t+1‖ ≤ 1/Real.pi ∧ picture N t = -8/27) ∧
      (∀ x ∈ targets, ∀ y ∈ targets,
          3 * dist (P x) (P y) ≤ (N:ℝ)^3 * dist (H x) (H y) ∧
          (N:ℝ)^3 * dist (H x) (H y) ≤ 42 * dist (P x) (P y)) := by
  obtain ⟨B,hB,h⟩ := selected_bridge
  obtain ⟨C,hC,ε,hε,he⟩ := marked_center le_rfl zero_lt_one
  refine ⟨B,hB,C,hC,ε,hε,?_⟩
  filter_upwards [h,he,eventually_gt_atTop 0,MeridianArc.scale B] with N hn hm hp hu
  obtain ⟨P,hP,hj,hc,h₀,h₁⟩ := hn
  obtain ⟨D,g,hg⟩ := hm
  have hh := center_phase hp hg.attachment hg.inside
  have hv := h₁ _ hh hg.center
  refine ⟨P,D,g,hP,hj,hc,h₀,hg,hv.symm,?_,?_,?_⟩
  · rw [comp_apply,← hv,OuterBridge.plane,hg.evaluate]
    exact (hg.inside.physical _ (mem_ball_self zero_lt_one)).1
  · exact ⟨_,⟨hh,hg.center⟩,fun _ hx => (h₁ _ hx.1 hx.2).trans hv.symm⟩
  exact fun x hx y hy => hu _ _ (hP.bounded x hx) (hP.bounded y hy)

end LeanLibrary.CenterHistory
