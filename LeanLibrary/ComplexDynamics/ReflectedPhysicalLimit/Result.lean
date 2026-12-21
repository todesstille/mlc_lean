module

public import LeanLibrary.ComplexDynamics.ReflectedPhysicalLimit.Mirror

/-! ReflectedPhysicalLimit — Result. -/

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

theorem reflection_shift (a : ℕ → ℂ) : orient (angleMirror ∘ a) = fun i => -(a i) := by
  funext i
  simp [orient,angleMirror]

/-- For a negative child, reflection changes both the sign of the clock
and the sign of the reciprocal of the original rotation. -/
theorem negative (e : UniformPhysicalBand.Setup ε d l μ C δ R L O T)
    (hs : Sign s) (hp : ∀ᶠ i in atTop, Pair δ (F₀ i) (Ω i) (a₀ i) s (k₀ i) (a₁ i) (i₁ i))
    (hr : ∀ᶠ i in atTop, ¬ 0 < (a₁ i).re)
    (d₀ : Approaches F₀ a₀ h₀ u₀ V₀) (d₁ : Approaches (reflect (nextBase O F₀ Ω a₀ s)) (angleMirror ∘ a₁) h₁ u₁ V₁) :
    let U₀ := maps T F₀ Ω a₀ (fun _ => s)
    let U₁ := maps (surface T) (nextBase O F₀ Ω a₀ s) (nextSet O F₀ Ω a₀ s) a₁ i₁
    let v := angleMirror ∘ a₁
    let H := ConicalTravel.threshold d
    ∃ G Z Y f g Z₁ Z₂, Series F₀ Ω a₀ s k₀ (width a₀ C) (width v C) R H G U₀ U₁ Z Y ∧
      Continued u₀ f H ∧ Anchored (reflect U₁) (reflect Z) v h₁ u₁ (-s) (1-C) d.H d.n g Z₁ Z₂ ∧
      Ends (fun i => -(a₁ i)) Y (1-C) f (mirror Z₁) (mirror Z₂) H := by
  obtain ⟨G,Z,Y,hq⟩ := create e hs hp
  let U₀ := maps T F₀ Ω a₀ (fun _ => s)
  let F₁ := nextBase O F₀ Ω a₀ s
  let Ω₁ := nextSet O F₀ Ω a₀ s
  let U₁ := maps (surface T) F₁ Ω₁ a₁ i₁
  let v := angleMirror ∘ a₁
  have he : Series F₀ Ω a₀ s k₀ (width a₀ C) (width v C) R (ConicalTravel.threshold d)
      G U₀ U₁ Z Y := by
    unfold Series at *
    filter_upwards [hq,hr] with i hi hi'
    have hh : (a₁ i)⁻¹.re ≤ 0 := by
      rw [inv_re];exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hi') (normSq_nonneg _)
    rw [abs_of_nonpos hh,← SignedOrbit.mirror_reciprocal] at hi
    exact hi
  have hf : ∀ᶠ i in atTop, Framed (reflect F₁ i) (v i) (reflect U₁ i) (width v C i) d.H d.n := by
    filter_upwards [hp,hr] with i hi hi'
    have hu := (e.precise.parent hi.based hi.parent hi.nonzero hi.side hs).1
    have hv₁ : angleMirror (a₁ i) ∈ ball (0:ℂ) δ := by simpa [angleMirror] using hi.child
    have hv₂ : angleMirror (a₁ i) ≠ 0 := by simp [angleMirror,hi.valid.1]
    have hv₃ : |(angleMirror (a₁ i)).im| ≤ (angleMirror (a₁ i)).re := by
      simpa [angleMirror,abs_of_nonpos (not_lt.mp hi')] using hi.valid.2
    obtain ⟨_,_,_,_,_,N,t,r,_,hb,_⟩ :=
      e.precise.parent (mirror_based hu.based) hv₁ hv₂ hv₃ hi.sign
    simp only [U₁,LinkedBand.maps,surface,ite_eq_right hi',reflect,mirror_twice]
    exact ⟨_,r,_,_,N,t,hb⟩
  obtain ⟨f,g,Z₁,Z₂,hf',ha,ht⟩ := reflected_child he d₀ d₁ hf hs
  rw [show orient v = _ from reflection_shift a₁] at ht
  exact ⟨G,Z,Y,f,g,Z₁,Z₂,he,hf',ha,ht⟩

end LeanLibrary.ReflectedPhysicalLimit
