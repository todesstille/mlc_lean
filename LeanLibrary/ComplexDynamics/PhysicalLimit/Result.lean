module

public import LeanLibrary.ComplexDynamics.PhysicalLimit.Ends

/-! PhysicalLimit — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalLimit
open LeanLibrary.ParentContinuation LeanLibrary.MovingHornLog LeanLibrary.LowerHornLimit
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
variable {D₀ : Set ℂ} {W₀ : ℕ → ℂ → ℂ}

structure Anchored (G₀ X : ℕ → ℂ → ℂ) (a₀ : ℕ → ℂ) (h U : ℂ → ℂ)
    (s : ℂ) (C H : ℝ) (n : ℕ) (g Z W : ℂ → ℂ) : Prop where
  repeller : Repeller h g C
  repeller_motion : ∀ w ∈ outlet C, Moves (OutletSelectionLimit.shifted a₀ G₀) g w
  first : Reading X U Z s target
  lift : Lift s target U Z
  last : Reading (OutletSelectionLimit.shifted a₀ X) g W s (outlet C)
  lower : ∀ l : ℕ, n ≤ l → 2+231*(n:ℝ)-l < C →
    ∃ x ∈ outlet C, x ∈ tube n l (lowerPoint H) ∧
      OutgoingRigidity.follows h OutgoingPassage.core l (g x) (U (lowerPoint H)) ∧
      W x = Z (lowerPoint H) - cost h l (g x) / ChildLift.factor s

variable {F₀ G₁ X₀ N₀ : ℕ → ℂ → ℂ} {a₁ : ℕ → ℂ} {H₁ : ℝ} {U₀ h₀ : ℂ → ℂ}

theorem joint_ends (dp : Ready F₀ a₁ G₁ X₀ h₀ U₀ S₀ H₁)
    (hf : CriticalInverse.Based h V) (hu : Reference h U)
    (b : BranchTransport.Family h V criticalValue (OutgoingPassage.changes F a₀) N₀ Ω)
    (hr : Range a₀ M C)
    (he : ∀ᶠ i in atTop, Framed (F i) (a₀ i) (G₀ i) (M i) H n)
    (hs : Sign s) (hL : ∀ᶠ i in atTop, Lift s (band (M i)) (G₀ i) (X i))
    (eq : RepresentsOn (charts F₀ a₁ G₁ X₀ H₁) X Y₀ M H₁) :
    ∃ f g Z W, Continued U₀ f H₁ ∧ Anchored G₀ X a₀ h U s C H n g Z W ∧
      Ends a₀ Y₀ C f Z W H₁ := by
  obtain ⟨f,hf',hp⟩ := ParentContinuation.limit dp
  obtain ⟨g,Z,W,hg,hm,hZ,hL',hW,ha⟩ := LowerHornLimit.both hf hu b hr he hs hL
  have ht : Tendsto M atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun r => ?_
    filter_upwards [hr.room,hr.grows.eventually (eventually_ge_atTop (r-C))] with i hi h
    linarith
  exact ⟨f,g,Z,W,hf',⟨hg,hm,hZ,hL',hW,ha⟩,
    fun _ => eq.incoming ht hZ hu.injective hp,
    fun _ => eq.outgoing hr hW hg.injective hp,by rw [Function.comp_apply,hL'.mark,hf'.mark]⟩

end LeanLibrary.PhysicalLimit
