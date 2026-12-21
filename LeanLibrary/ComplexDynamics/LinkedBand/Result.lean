module

public import LeanLibrary.ComplexDynamics.LinkedBand.Pair

/-! LinkedBand — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LinkedBand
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

/-- The convergence and finite exact times refer to the very same physical
functions, even when the digits vary. -/
theorem positive (e : UniformPhysicalBand.Setup ε d l μ C δ R L O T)
    (hs : Sign s) (hp : ∀ᶠ i in atTop, Pair δ (F₀ i) (Ω i) (a₀ i) s (k₀ i) (a₁ i) (i₁ i))
    (hr : ∀ᶠ i in atTop, 0 < (a₁ i).re)
    (d₀ : Approaches F₀ a₀ h₀ u₀ V₀) (d₁ : Approaches (nextBase O F₀ Ω a₀ s) a₁ h₁ u₁ V₁) :
    let U₀ := maps T F₀ Ω a₀ (fun _ => s)
    let U₁ := maps (surface T) (nextBase O F₀ Ω a₀ s) (nextSet O F₀ Ω a₀ s) a₁ i₁
    let H := ConicalTravel.threshold d
    ∃ G Z Y f g Z₁ Z₂, Series F₀ Ω a₀ s k₀ (width a₀ C) (width a₁ C) R H G U₀ U₁ Z Y ∧
      Continued u₀ f H ∧ Anchored U₁ Z a₁ h₁ u₁ s (1-C) d.H d.n g Z₁ Z₂ ∧
      Ends a₁ Y (1-C) f Z₁ Z₂ H := by
  obtain ⟨G,Z,Y,hq⟩ := create e hs hp
  let U₀ := maps T F₀ Ω a₀ (fun _ => s)
  let F₁ := nextBase O F₀ Ω a₀ s
  let Ω₁ := nextSet O F₀ Ω a₀ s
  let U₁ := maps (surface T) F₁ Ω₁ a₁ i₁
  have he : Series F₀ Ω a₀ s k₀ (width a₀ C) (width a₁ C) R (ConicalTravel.threshold d)
      G U₀ U₁ Z Y := by
    unfold Series at *
    filter_upwards [hq,hr] with i hi hi'
    have hh : 0 ≤ (a₁ i)⁻¹.re := by rw [inv_re];exact div_nonneg hi'.le (normSq_nonneg _)
    rw [abs_of_nonneg hh] at hi
    exact hi
  have hf : ∀ᶠ i in atTop, Framed (F₁ i) (a₁ i) (U₁ i) (width a₁ C i) d.H d.n := by
    filter_upwards [hp,hr] with i hi hi'
    have hu := (e.precise.parent hi.based hi.parent hi.nonzero hi.side hs).1
    have hc : |(a₁ i).im| ≤ (a₁ i).re := by simpa [abs_of_pos hi'] using hi.valid.2
    obtain ⟨_,_,_,_,_,N,t,r,_,hb,_⟩ :=
      e.precise.parent hu.based hi.child hi.valid.1 hc hi.sign
    simp only [U₁,maps,surface,ite_eq_left hi']
    exact ⟨_,r,_,_,N,t,hb⟩
  obtain ⟨f,g,Z₁,Z₂,hf',ha,ht⟩ := he.positive d₀ d₁ hf hs
  exact ⟨G,Z,Y,f,g,Z₁,Z₂,he,hf',ha,ht⟩

end LeanLibrary.LinkedBand
