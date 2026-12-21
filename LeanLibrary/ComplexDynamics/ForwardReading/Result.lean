module

public import LeanLibrary.ComplexDynamics.ForwardReading.Uniform

/-! ForwardReading — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ForwardReading
open LeanLibrary.ReflectedPhysicalLimit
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

theorem direct (q : Series F₀ Ω a₀ s k₀ (width a₀ C) (width a₁ C) R H G₀ U₀ U₁ Z₁ Y₀)
    (d₀ : Approaches F₀ a₀ h₀ u₀ V₀) (d₁ : Approaches F₁ a₁ h₁ u₁ V₁)
    (ha : Anchored U₁ Z₁ a₁ h₁ u₁ s (1-C) H₁ n g Z W) :
    Both F₀ Ω a₀ s U₀ (width a₀ C) Y₀ U₁ Z₁ a₁ (1-C) := by
  refine two (W := W) q (d₀.width_limit C) (d₁.width_limit C) (d₁.range C) ha.first.moves ?_
  intro z hz
  exact ha.last.moves z ((outlet_open _).interior_eq.symm ▸ hz)

theorem reversed (q : Series F₀ Ω a₀ s k₀ (width a₀ C) (width a₁ C) R H G₀ U₀ U₁ Z₁ Y₀)
    (d₀ : Approaches F₀ a₀ h₀ u₀ V₀) (d₁ : Approaches F₁ a₁ h₁ u₁ V₁)
    (ha : Anchored (reflect U₁) (reflect Z₁) a₁ h₁ u₁ (-s) (1-C) H₁ n g Z W) :
    Both F₀ Ω a₀ s U₀ (width a₀ C) Y₀ U₁ Z₁ (orient a₁) (1-C) := by
  have hr : OutletSelectionLimit.Range (orient a₁) (width a₁ C) (1-C) := by
    constructor
    · simpa only [orient,← conj_inv,conj_re] using d₁.grows
    simpa only [orient,← conj_inv,conj_re] using (d₁.range C).room
  refine two (Z := mirror Z) (W := mirror W) q (d₀.width_limit C) (d₁.width_limit C) hr ?_ ?_
  · intro z hz
    have hh := flip_moves (ha.first.moves _ (flip_target hz))
    rwa [twice] at hh
  intro z hz
  have hh : conj z ∈ outlet (1-C) := by simpa [outlet] using hz
  have hm := flip_moves (ha.last.moves _ ((outlet_open _).interior_eq.symm ▸ hh))
  rwa [← flip_shift,twice] at hm

/-- Assemble the projection with the exact same witnesses, on arbitrary
pairs of compacta in the two end domains. -/
theorem positive (e : UniformPhysicalBand.Setup ε d l μ C δ R L O T)
    (hs : Sign s) (hp : ∀ᶠ i in atTop, Pair δ (F₀ i) (Ω i) (a₀ i) s (k₀ i) (a₁ i) (i₁ i))
    (hr : ∀ᶠ i in atTop, 0 < (a₁ i).re)
    (d₀ : Approaches F₀ a₀ h₀ u₀ V₀) (d₁ : Approaches (nextBase O F₀ Ω a₀ s) a₁ h₁ u₁ V₁) :
    let U₀ := LinkedBand.maps T F₀ Ω a₀ (fun _ => s)
    let U₁ := LinkedBand.maps (surface T) (nextBase O F₀ Ω a₀ s) (nextSet O F₀ Ω a₀ s) a₁ i₁
    let H := ConicalTravel.threshold d
    ∃ G Z Y f g Z₁ Z₂, Series F₀ Ω a₀ s k₀ (width a₀ C) (width a₁ C) R H G U₀ U₁ Z Y ∧
      Continued u₀ f H ∧ Anchored U₁ Z a₁ h₁ u₁ s (1-C) d.H d.n g Z₁ Z₂ ∧
      Ends a₁ Y (1-C) f Z₁ Z₂ H ∧ Both F₀ Ω a₀ s U₀ (width a₀ C) Y U₁ Z a₁ (1-C) := by
  obtain ⟨G,Z,Y,f,g,Z₁,Z₂,hq,hf,ha,ht⟩ := LinkedBand.positive e hs hp hr d₀ d₁
  exact ⟨G,Z,Y,f,g,Z₁,Z₂,hq,hf,ha,ht,direct hq d₀ d₁ ha⟩

theorem negative (e : UniformPhysicalBand.Setup ε d l μ C δ R L O T)
    (hs : Sign s) (hp : ∀ᶠ i in atTop, Pair δ (F₀ i) (Ω i) (a₀ i) s (k₀ i) (a₁ i) (i₁ i))
    (hr : ∀ᶠ i in atTop, ¬ 0 < (a₁ i).re)
    (d₀ : Approaches F₀ a₀ h₀ u₀ V₀) (d₁ : Approaches (reflect (nextBase O F₀ Ω a₀ s)) (angleMirror ∘ a₁) h₁ u₁ V₁) :
    let U₀ := LinkedBand.maps T F₀ Ω a₀ (fun _ => s)
    let U₁ := LinkedBand.maps (surface T) (nextBase O F₀ Ω a₀ s) (nextSet O F₀ Ω a₀ s) a₁ i₁
    let v := angleMirror ∘ a₁
    let H := ConicalTravel.threshold d
    ∃ G Z Y f g Z₁ Z₂, Series F₀ Ω a₀ s k₀ (width a₀ C) (width v C) R H G U₀ U₁ Z Y ∧
      Continued u₀ f H ∧ Anchored (reflect U₁) (reflect Z) v h₁ u₁ (-s) (1-C) d.H d.n g Z₁ Z₂ ∧
      Ends (fun i => -(a₁ i)) Y (1-C) f (mirror Z₁) (mirror Z₂) H ∧
      Both F₀ Ω a₀ s U₀ (width a₀ C) Y U₁ Z (fun i => -(a₁ i)) (1-C) := by
  obtain ⟨G,Z,Y,f,g,Z₁,Z₂,hq,hf,ha,ht⟩ := ReflectedPhysicalLimit.negative e hs hp hr d₀ d₁
  have hb := reversed hq d₀ d₁ ha
  rw [reflection_shift] at hb
  exact ⟨G,Z,Y,f,g,Z₁,Z₂,hq,hf,ha,ht,hb⟩

end LeanLibrary.ForwardReading
