module

public import LeanLibrary.ComplexDynamics.LinkedBand.Calibrate

/-! LinkedBand — Series. -/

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

structure Approaches (F : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (h u : ℂ → ℂ) (V : Set ℂ) : Prop where
  grows : Tendsto (fun j => (a j)⁻¹.re) atTop atTop
  based : CriticalInverse.Based h V
  model : Reference h u
  family : ∃ N Ω, BranchTransport.Family h V criticalValue (OutgoingPassage.changes F a) N Ω

def width (a : ℕ → ℂ) (C : ℝ) (i : ℕ) := (a i)⁻¹.re-C+1

theorem Approaches.width_limit (d : Approaches F₀ a₀ h₀ u₀ V₀) (C : ℝ) :
    Tendsto (width a₀ C) atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun r => ?_
  filter_upwards [d.grows.eventually (eventually_ge_atTop (r+C))] with i hi
  unfold width
  linarith

theorem Approaches.range (d : Approaches F₀ a₀ h₀ u₀ V₀) (C : ℝ) :
    Range a₀ (width a₀ C) (1-C) :=
  ⟨d.grows,Eventually.of_forall fun _ => by unfold width;linarith⟩

def Series (F₀ : ℕ → ℂ → ℂ) (Ω : ℕ → Set ℂ) (a₀ : ℕ → ℂ) (s : ℂ)
    (k₀ : ℕ → ℤ) (M M₁ : ℕ → ℝ) (R H : ℝ) (G₀ U₀ U₁ Z₁ Y₀ : ℕ → ℂ → ℂ) :=
  ∀ᶠ i in atTop, Linked (F₀ i) (Ω i) (a₀ i) s (k₀ i).natAbs (M i) (M₁ i) R H
    (G₀ i) (U₀ i) (U₁ i) (Z₁ i) (Y₀ i)

theorem Series.parent (q : Series F₀ Ω a₀ s k₀ (width a₀ C) M₁ R H G₀ U₀ U₁ Z₁ Y₀)
    (d₀ : Approaches F₀ a₀ h₀ u₀ V₀) :
    Ready F₀ a₀ G₀ U₀ h₀ u₀ V₀ H :=
  ⟨⟨_,d₀.width_limit C,q.mono fun _ hi => ⟨hi.room,hi.clear,_,hi.principal⟩⟩,
    d₀.based,d₀.model,d₀.family⟩

theorem Series.positive (q : Series F₀ Ω a₀ s k₀ (width a₀ C) (width a₁ C) R H G₀ U₀ U₁ Z₁ Y₀)
    (d₀ : Approaches F₀ a₀ h₀ u₀ V₀) (d₁ : Approaches F₁ a₁ h₁ u₁ V₁)
    (he : ∀ᶠ i in atTop, Framed (F₁ i) (a₁ i) (U₁ i) (width a₁ C i) H₁ n)
    (hs : Sign s) :
    ∃ f g Z W, Continued u₀ f H ∧ Anchored U₁ Z₁ a₁ h₁ u₁ s (1-C) H₁ n g Z W ∧
      Ends a₁ Y₀ (1-C) f Z W H := by
  obtain ⟨N,S,hb⟩ := d₁.family
  exact joint_ends (q.parent d₀) d₁.based d₁.model hb (d₁.range C) he hs
    (q.mono fun _ hi => hi.lift) (q.mono fun _ hi => ⟨hi.located.in_cover,hi.factors⟩)

end LeanLibrary.LinkedBand
