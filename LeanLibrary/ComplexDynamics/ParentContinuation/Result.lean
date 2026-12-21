module

public import LeanLibrary.ComplexDynamics.ParentContinuation.Continue
public import TauCeti.Analysis.Complex.Conformal.Vitali

/-! ParentContinuation — Result. -/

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

def charts (F : ℕ → ℂ → ℂ) (a₀ : ℕ → ℂ) (G₀ X : ℕ → ℂ → ℂ) (H : ℝ) (i : ℕ) :=
  CriticalUnion.joint (F i) (a₀ i) (G₀ i) (X i) H

structure Ready (F : ℕ → ℂ → ℂ) (a₀ : ℕ → ℂ) (G₀ X : ℕ → ℂ → ℂ)
    (h U : ℂ → ℂ) (V : Set ℂ) (H : ℝ) : Prop where
  sequence : ∃ M, Tendsto M atTop atTop ∧ ∀ᶠ i in atTop,
    ConicalChart.Room (F i) (a₀ i) (X i) (M i) H ∧ MarkedCut.Clear (F i) (a₀ i) (M i) (X i) ∧
    ∃ S, CriticalInverse.Principal (F i) S (G₀ i)
  based : CriticalInverse.Based h V
  model : Reference h U
  family : ∃ N Ω, BranchTransport.Family h V criticalValue (OutgoingPassage.changes F a₀) N Ω

theorem limit (d : Ready F a₀ G₀ X h U V H) :
    ∃ f, Continued U f H ∧ ∀ z ∈ CriticalUnion.cover H, Moves (charts F a₀ G₀ X H) f z := by
  obtain ⟨M,ht,he⟩ := d.sequence
  obtain ⟨N,Ω,hb⟩ := d.family
  have h₀ := PetalLimit.from_normalized d.based d.model ht hb
    (he.mono fun _ hi => hi.1.strip.input) (he.mono fun _ hi => hi.2.1.toNormalized)
  apply continue_parent _ h₀.changes d.model
  filter_upwards [he] with i hi
  obtain ⟨u,c,S,p⟩ := hi
  refine ⟨patch u c p,?_,?_⟩
  · rw [charts,mid_value (show narrow 0 from origin),point_mark c]
  intro z hz
  rcases hz with hm|hh
  · rw [charts,mid_value (show narrow z from hm)]
    exact (PetalExtension.avoids c p (inside_left c hm)).1
  rw [charts,CriticalUnion.high_value u c p hh]
  exact u.nonzero p.based (high_cone hh)

end LeanLibrary.ParentContinuation
