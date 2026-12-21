module

public import LeanLibrary.ComplexDynamics.OutgoingPassage.Repeller

/-! OutgoingPassage — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingPassage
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

theorem outgoing (hf : CriticalInverse.Based h V) (hu : Reference h U)
    (b : BranchTransport.Family h V criticalValue (changes F a₀) G₀ Ω)
    (d : Range a₀ M C)
    (hs : ∀ᶠ i in atTop, Framed (F i) (a₀ i) (X i) (M i) H n) :
    ∃ (g S : ℂ → ℂ) (m : ℕ), n ≤ m ∧ Repeller h g C ∧
      (∀ w ∈ outlet C, Moves (OutletSelectionLimit.shifted a₀ X) g w) ∧
      OutgoingRigidity.Trace g U h core C H (330*n) m S :=
  (moving_of_family hf hu b d hs).repeller
    (fun _ hz => SourceMotion.family_limit b (hf.contains hz))

variable {d : Profile} {L : (ℂ → ℂ) → ℂ → ℂ} {O T : Operator} {i₀ : ℕ → ℂ}

theorem frames (e : Precise ε d l μ C δ L O T)
    (hs : ∀ᶠ i in atTop, CriticalInverse.Based (F i) (Ω i) ∧ a₀ i ∈ ball (0:ℂ) δ ∧
      a₀ i ≠ 0 ∧ |(a₀ i).im| ≤ (a₀ i).re ∧ Sign (i₀ i)) :
    ∀ᶠ i in atTop, Framed (F i) (a₀ i) (T (F i) (Ω i) (a₀ i) (i₀ i))
      ((a₀ i)⁻¹.re-C+1) d.H d.n := by
  filter_upwards [hs] with i hi
  obtain ⟨hb,ha,hn,hr,hsg⟩ := hi
  obtain ⟨_,_,_,_,_,N,t,r,_,hf,_⟩ := e.parent hb ha hn hr hsg
  exact ⟨_,r,_,_,N,t,hf⟩

/-- The shift is by +1/a. No bounded-imaginary-part restriction on its reciprocal. -/
theorem calibrated {Ω₀ : ℕ → Set ℂ} (e : Precise ε d l μ C δ L O T)
    (hf : CriticalInverse.Based h V) (hu : Reference h U)
    (b : BranchTransport.Family h V criticalValue (changes F a₀) G₀ Ω₀)
    (ht : Tendsto (fun i => (a₀ i)⁻¹.re) atTop atTop)
    (hs : ∀ᶠ i in atTop, CriticalInverse.Based (F i) (Ω i) ∧ a₀ i ∈ ball (0:ℂ) δ ∧
      a₀ i ≠ 0 ∧ |(a₀ i).im| ≤ (a₀ i).re ∧ Sign (i₀ i)) :
    ∃ (g S : ℂ → ℂ) (m : ℕ), d.n ≤ m ∧ Repeller h g (1-C) ∧
      (∀ w ∈ outlet (1-C), Moves
        (fun i z => T (F i) (Ω i) (a₀ i) (i₀ i) (z+(a₀ i)⁻¹)) g w) ∧
      OutgoingRigidity.Trace g U h core (1-C) d.H (330*d.n) m S :=
  outgoing hf hu b ⟨ht,Eventually.of_forall fun _ => by linarith⟩ (frames e hs)

end LeanLibrary.OutgoingPassage
