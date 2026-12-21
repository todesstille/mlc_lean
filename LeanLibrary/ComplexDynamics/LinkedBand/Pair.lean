module

public import LeanLibrary.ComplexDynamics.LinkedBand.Series

/-! LinkedBand — Pair. -/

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

structure Pair (δ : ℝ) (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) (k : ℤ) (v i : ℂ) : Prop where
  based : CriticalInverse.Based h V
  parent : a ∈ ball (0:ℂ) δ
  nonzero : a ≠ 0
  side : |a.im| ≤ a.re
  child : v ∈ ball (0:ℂ) δ
  valid : LiftSeam.sector v
  sign : Sign i
  slope : TiltedAngle v
  phase : -angle h a s = v-k
  orientation : s * k = (k.natAbs:ℂ)
  large : k ≠ 0

def maps (T : Operator) (F : ℕ → ℂ → ℂ) (Ω : ℕ → Set ℂ) (a : ℕ → ℂ) (s : ℕ → ℂ) :=
  fun i => T (F i) (Ω i) (a i) (s i)

def nextBase (O : Operator) (F : ℕ → ℂ → ℂ) (Ω : ℕ → Set ℂ) (a : ℕ → ℂ) (s : ℂ) :=
  fun i => restriction (O (F i) (Ω i) (a i) s)

def nextSet (O : Operator) (F : ℕ → ℂ → ℂ) (Ω : ℕ → Set ℂ) (a : ℕ → ℂ) (s : ℂ) :=
  fun i => O (F i) (Ω i) (a i) s '' domainV

theorem create (e : UniformPhysicalBand.Setup ε d l μ C δ R L O T)
    (hs : Sign s) (hp : ∀ᶠ i in atTop, Pair δ (F₀ i) (Ω i) (a₀ i) s (k₀ i) (a₁ i) (i₁ i)) :
    let U₀ := maps T F₀ Ω a₀ (fun _ => s)
    let F₁ := nextBase O F₀ Ω a₀ s
    let V₁ := nextSet O F₀ Ω a₀ s
    let U₁ := maps (surface T) F₁ V₁ a₁ i₁
    ∃ G Z Y, Series F₀ Ω a₀ s k₀ (width a₀ C) (fun i => |(a₁ i)⁻¹.re|-C+1)
      R (ConicalTravel.threshold d) G U₀ U₁ Z Y := by
  obtain ⟨_,hb,hc⟩ := e.choices
  obtain ⟨j,hj⟩ := eventually_atTop.mp hp
  have he (i : ℕ) (hi : j ≤ i) :=
    let p := hj i hi
    calibrate e.precise hb e.width hc p.based p.parent p.nonzero p.side hs
      p.child p.valid p.sign p.slope p.phase p.orientation p.large
  choose! G Z Y hq using he
  exact ⟨G,Z,Y,(eventually_ge_atTop j).mono hq⟩

end LeanLibrary.LinkedBand
