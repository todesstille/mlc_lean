module

public import LeanLibrary.ComplexDynamics.CuspMirror.Symmetry

/-! CuspMirror — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspMirror

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

theorem conjugate_bridge :
    ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∃ P,
      Bridge N B P ∧ InjOn (OuterBridge.plane N ∘ P) targets ∧
        ContinuousOn (OuterBridge.plane N ∘ P) targets ∧
        OuterBridge.plane N (P (OuterBridge.lower centerMark)) =
          conj (OuterBridge.plane N (P (axis centerMark))) := by
  have ht := TransitArcs.marked.1
  obtain ⟨B,hB,h⟩ := symmetric OuterBridge.compact targets_mem
    (Or.inl (Or.inl (mem_image_of_mem axis ht)))
    (Or.inl (Or.inr (mem_image_of_mem OuterBridge.lower ht)))
    (by simp [OuterBridge.lower,axis]) marks_sq.1
  have hl : ∀ᶠ a : ℂ in 𝓝 0, 1/2 < ‖turn a‖ :=
    turn_jet.2.2.continuousAt.norm.eventually (lt_mem_nhds (by norm_num [turn_jet.2.1]))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hl
  refine ⟨B,hB,?_⟩
  filter_upwards [h,physical B,exact_period B,angle_small B hr] with N hn hh hp ha
  obtain ⟨P,hc,hj,hc₀,he⟩ := hn
  have hb (u) (hu : u ∈ targets) := (he u hu).1
  have hm : MapsTo P targets (closedBall 0 B) := fun _ hu => mem_closedBall_zero_iff.mpr (hb _ hu)
  have he' (u) (hu : u ∈ targets) := (he u hu).2
  have ht (u) (hu : u ∈ targets) := (hr' (ha _ (hm hu)).1).le
  have hi : Injective axis := fun _ _ he => ofReal_injective (mul_right_cancel₀ I_ne_zero he)
  refine ⟨P,⟨hc,hj,hb,he',?_,?_,?_⟩,hh.1.comp hj hm,hh.2.comp hc hm,hc₀⟩
  · exact make_arc hc hj hb he' hp ht axis_cont hi
      (fun _ hx => Or.inl (Or.inl (mem_image_of_mem axis hx))) (fun _ => rfl)
  · exact make_arc hc hj hb he' hp ht axis_cont.neg (fun _ _ h => hi (neg_injective h))
      (fun _ hx => Or.inl (Or.inr (mem_image_of_mem OuterBridge.lower hx))) (fun _ => neg_sq _)
  intro x hx
  have hx' : rim x ∈ targets := Or.inr (mem_image_of_mem rim hx)
  exact radius_escape (ht _ hx') (he' _ hx') (norm_rim x)

end LeanLibrary.CuspMirror
