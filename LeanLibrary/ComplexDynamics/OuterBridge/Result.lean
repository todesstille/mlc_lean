module

public import LeanLibrary.ComplexDynamics.OuterBridge.Physical

/-! OuterBridge — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OuterBridge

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
open LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

theorem bridges :
    ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∃ P,
      Bridge N B P ∧ InjOn (plane N ∘ P) targets ∧ ContinuousOn (plane N ∘ P) targets := by
  obtain ⟨B,hB,h⟩ := untwisted_target OuterBridge.compact targets_mem
  have hl : ∀ᶠ a : ℂ in 𝓝 0, 1/2 < ‖turn a‖ :=
    turn_jet.2.2.continuousAt.norm.eventually (lt_mem_nhds (by norm_num [turn_jet.2.1]))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hl
  refine ⟨B,hB,?_⟩
  filter_upwards [h,physical B,exact_period B,angle_small B hr] with N hn hh hp ha
  obtain ⟨P,hc,_,hj,he⟩ := hn
  have hb (u) (hu : u ∈ targets) := (he u hu).1
  have hm : MapsTo P targets (closedBall 0 B) := fun _ hu => mem_closedBall_zero_iff.mpr (hb _ hu)
  have he' (u) (hu : u ∈ targets) := (he u hu).2.1
  have ht (u) (hu : u ∈ targets) := (hr' (ha _ (hm hu)).1).le
  have hi : Injective axis := fun _ _ he => ofReal_injective (mul_right_cancel₀ I_ne_zero he)
  refine ⟨P,⟨hc,hj,hb,he',?_,?_,?_⟩,hh.1.comp hj hm,hh.2.comp hc hm⟩
  · exact make_arc hc hj hb he' hp ht axis_cont hi
      (fun _ hx => Or.inl (Or.inl (mem_image_of_mem axis hx))) (fun _ => rfl)
  · exact make_arc hc hj hb he' hp ht axis_cont.neg (fun _ _ h => hi (neg_injective h))
      (fun _ hx => Or.inl (Or.inr (mem_image_of_mem lower hx))) (fun _ => neg_sq _)
  intro x hx
  have hx' : rim x ∈ targets := Or.inr (mem_image_of_mem rim hx)
  exact radius_escape (ht _ hx') (he' _ hx') (norm_rim x)

theorem connected : IsConnected targets := by
  have h₀ : (2:ℝ) ∈ interval := by norm_num [interval]
  have hπ : -(Real.pi/2) ≤ Real.pi/2 := by linarith [Real.pi_pos]
  have hu : axis 2 ∈ rim '' rangeR := ⟨_,right_mem_Icc.mpr hπ,endpoints.2⟩
  have hl : lower 2 ∈ rim '' rangeR := ⟨_,left_mem_Icc.mpr hπ,endpoints.1⟩
  refine ⟨⟨_,Or.inr hu⟩,?_⟩
  rw [targets,union_assoc]
  apply IsPreconnected.union (axis 2) (mem_image_of_mem _ h₀) (Or.inr hu)
  · exact isPreconnected_Icc.image _ axis_cont.continuousOn
  exact IsPreconnected.union _ (mem_image_of_mem _ h₀) hl
    (isPreconnected_Icc.image _ axis_cont.neg.continuousOn)
    (isPreconnected_Icc.image _ (by unfold rim;fun_prop))

end LeanLibrary.OuterBridge
