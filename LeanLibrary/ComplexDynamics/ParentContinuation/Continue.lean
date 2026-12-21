module

public import LeanLibrary.ComplexDynamics.ParentContinuation.Vitali
public import TauCeti.Analysis.Complex.Conformal.Vitali

/-! ParentContinuation — Continue. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParentContinuation
open LeanLibrary.CriticalUnion
open LeanLibrary.OutgoingPassage
open LeanLibrary.OutgoingRigidity LeanLibrary.OutletSelectionLimit LeanLibrary.AnalyticMotion
open LeanLibrary.OutgoingTrace LeanLibrary.UpperHornAnchor
open LeanLibrary.TransportWinding
open LeanLibrary.ExteriorCylinder LeanLibrary.SignedFamily LeanLibrary.PetalSaturation
open LeanLibrary.ReflectedChild LeanLibrary.CriticalChartBox LeanLibrary.ReflectedLift
open LeanLibrary.SectorReflection LeanLibrary.SignedOrbit
open LeanLibrary.CalibratedPanel LeanLibrary.CommonPetal LeanLibrary.FamilyReturn
open LeanLibrary.CriticalChartStep LeanLibrary.ExteriorStep
open scoped ComplexConjugate
open LeanLibrary.ChildOverlap
open LeanLibrary.ChildLift
open LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}
variable {Y : ℂ → ℂ} {A : Set ℂ} {P : ℝ}
variable {S₀ : Set ℂ} {G : ℂ → ℂ}
variable {g j f : ℂ → ℂ}

variable {E₀ : ℂ → ℂ}

variable {C δ μ : ℝ} {a₀ : ℕ → ℂ} {M : ℕ → ℝ} {F X G₀ : ℕ → ℂ → ℂ} {Ω : ℕ → Set ℂ}
variable {A₀ : ℕ → Set ℂ} {c : ℂ}
variable {Y₀ : ℕ → ℂ → ℂ}

structure Continued (U f : ℂ → ℂ) (H : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ f (CriticalUnion.cover H)
  injective : InjOn f CriticalUnion.middle
  agrees : ∀ z ∈ overlap, f z = U (z+1)
  mark : f 0 = criticalValue
  avoids : ∀ z ∈ CriticalUnion.cover H, f z ≠ 0

theorem origin : (0:ℂ) ∈ CriticalUnion.middle := by simp [CriticalUnion.middle,narrow]

theorem Continued.unique (p : Continued U f H) (q : Continued U g H) :
    EqOn f g (CriticalUnion.cover H) := by
  apply p.analytic.eqOn_of_preconnected_of_frequently_eq q.analytic (connected H)
    (overlap_in H (by norm_num [overlap] : (1/2:ℂ) ∈ overlap))
  exact (frequently_mem_iff_neBot.mpr (show (𝓝[≠] (1/2:ℂ) ⊓ 𝓟 overlap).NeBot from
    overlap_acc)).mono (fun _ hz => (p.agrees _ hz).trans (q.agrees _ hz).symm)

theorem continue_parent (d : ∀ᶠ i in atTop, Patch (F i) (X i) H ∧ F i 0 = criticalValue ∧
    ∀ z ∈ CriticalUnion.cover H, F i z ≠ 0)
    (hu : ∀ w : ℂ, 1 < w.re → Moves X U w) (hU : Reference h U) :
    ∃ f, Continued U f H ∧ ∀ z ∈ CriticalUnion.cover H, Moves F f z := by
  obtain ⟨f,hf,he⟩ := propagate (d.mono fun _ hi => hi.1) hu
  have ha : AnalyticOnNhd ℂ f (CriticalUnion.cover H) := fun _ hz => (hf _ hz).analytic
  have hl := (joint_iff (cover_open H) ha.continuousOn).mp (fun _ hz => (hf _ hz).limit)
  have h₀ : (0:ℂ) ∈ CriticalUnion.cover H := Or.inl origin
  have hm : f 0 = criticalValue := tendsto_nhds_unique_of_eventuallyEq
    (hl.tendsto_at h₀) tendsto_const_nhds (d.mono fun _ hi => hi.2.1)
  have hd := d.mono fun _ hi => hi.1.analytic.differentiableOn
  have hsub : CriticalUnion.middle ⊆ CriticalUnion.cover H := subset_union_left
  refine ⟨f,⟨ha,?_,he,hm,?_⟩,hf⟩
  · rcases TauCeti.hurwitz_injOn CriticalUnion.middle_open middle_convex.isPreconnected
      (hd.mono (fun _ hi => hi.mono hsub)) (hl.mono hsub)
      (d.mono fun _ hi => hi.1.injective).frequently with hi|⟨b,hb⟩
    · exact hi
    have hh : (1/2:ℂ) ∈ overlap := by norm_num [overlap]
    have hc : U (1/2+1) = U 1 := by
      rw [← he _ hh,hb _ (source_mid ⟨hh.1.le,hh.2⟩),← hb _ origin,hm,hU.marked]
    have ht := hU.injective (by norm_num [target] : (1/2+1:ℂ) ∈ target)
      AttractingSector.one_mem hc
    norm_num at ht
  apply TauCeti.hurwitz_forall_ne (cover_open H) (connected H) hd hl
    (d.mono fun _ hi => hi.2.2).frequently
  intro hn
  have hx := hn _ h₀
  rw [hm] at hx
  norm_num [criticalValue] at hx

end LeanLibrary.ParentContinuation
