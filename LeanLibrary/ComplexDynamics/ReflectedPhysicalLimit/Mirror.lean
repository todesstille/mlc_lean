module

public import LeanLibrary.ComplexDynamics.ReflectedPhysicalLimit.Flip

/-! ReflectedPhysicalLimit — Mirror. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReflectedPhysicalLimit
open LeanLibrary.LinkedBand LeanLibrary.AnalyticMotion
open LeanLibrary.MovingHornLog LeanLibrary.LowerHornLimit LeanLibrary.OutgoingRigidity
open LeanLibrary.PhysicalBand LeanLibrary.PhysicalLimit LeanLibrary.ParentContinuation
open LeanLibrary.LogarithmicCover LeanLibrary.SignedCriticalChart
open LeanLibrary.BandContinuation
open LeanLibrary.CriticalUnion
open LeanLibrary.ConicalChart
open LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel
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

variable {d : Profile} {C δ μ : ℝ} {L : (ℂ → ℂ) → ℂ → ℂ} {O T : Operator} {i : ℂ}

variable {j' k' : ℤ} {p q r' : ℕ}


open LeanLibrary.OutgoingPassage LeanLibrary.OutletSelectionLimit

variable {F₀ F₁ G₀ U₀ U₁ Z₁ Y₀ : ℕ → ℂ → ℂ} {a₀ a₁ : ℕ → ℂ}
variable {M M₁ : ℕ → ℝ} {Ω : ℕ → Set ℂ} {k₀ : ℕ → ℤ}
variable {u₀ u₁ h₀ h₁ : ℂ → ℂ} {V₀ V₁ : Set ℂ} {H₁ : ℝ}

variable {i₁ : ℕ → ℂ}

theorem reflected_child
    (q : Series F₀ Ω a₀ s k₀ (width a₀ C) (width a₁ C) R H G₀ U₀ U₁ Z₁ Y₀)
    (d₀ : Approaches F₀ a₀ h₀ u₀ V₀) (d₁ : Approaches F₁ a₁ h₁ u₁ V₁)
    (he : ∀ᶠ i in atTop, Framed (F₁ i) (a₁ i) (reflect U₁ i) (width a₁ C i) H₁ n)
    (hs : Sign s) :
    ∃ f g Z W, Continued u₀ f H ∧
      Anchored (reflect U₁) (reflect Z₁) a₁ h₁ u₁ (-s) (1-C) H₁ n g Z W ∧
      Ends (orient a₁) Y₀ (1-C) f (mirror Z) (mirror W) H := by
  obtain ⟨N,S,hb⟩ := d₁.family
  obtain ⟨f,hf,hp⟩ := ParentContinuation.limit (q.parent d₀)
  have hl : ∀ᶠ i in atTop, Lift (-s) (band (width a₁ C i)) (reflect U₁ i) (reflect Z₁ i) := by
    refine q.mono fun _ hi => ReflectedChild.reflected_lift ?_ (ReflectedChild.flip_sign hs)
    rw [neg_neg]
    exact hi.lift
  obtain ⟨g,Z,W,hg,hm,hZ,hL',hW,ha⟩ :=
    LowerHornLimit.both d₁.based d₁.model hb (d₁.range C) he (ReflectedChild.flip_sign hs) hl
  let P := charts F₀ a₀ G₀ U₀ H
  have eq : RepresentsOn (reflect P) (reflect Z₁) (reflect Y₀) (width a₁ C) H := by
    unfold RepresentsOn
    filter_upwards [q] with i hi
    refine ⟨fun z hz => flip_cover (hi.located.in_cover (ReflectedChild.conj_band hz)),?_⟩
    intro z hz
    change conj (Y₀ i (conj z)) = (mirror (P i) ∘ mirror (Z₁ i)) z
    rw [← flip_comp]
    exact congrArg (fun z : ℂ => conj z) (hi.factors (ReflectedChild.conj_band hz))
  have hp' : ∀ z ∈ CriticalUnion.cover H, Moves (reflect P) (mirror f) z :=
    fun _ hz => flip_moves (hp _ (flip_cover hz))
  have ht : Ends a₁ (reflect Y₀) (1-C) (mirror f) Z W H :=
    ⟨fun _ => eq.incoming (d₁.width_limit C) hZ d₁.model.injective hp',
     fun _ => eq.outgoing (d₁.range C) hW hg.injective hp',
     by rw [Function.comp_apply,hL'.mark,mirror,map_zero,hf.mark,value_real]⟩
  have hv := flip_ends ht
  rw [twice,mirror_twice] at hv
  exact ⟨f,g,Z,W,hf,⟨hg,hm,hZ,hL',hW,ha⟩,hv⟩

end LeanLibrary.ReflectedPhysicalLimit
