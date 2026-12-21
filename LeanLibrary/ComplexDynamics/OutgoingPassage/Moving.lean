module

public import LeanLibrary.ComplexDynamics.OutgoingPassage.Frame

/-! OutgoingPassage — Moving. -/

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

def changes (F : ℕ → ℂ → ℂ) (a₀ : ℕ → ℂ) (n : ℕ) := twist (F n) (turn (a₀ n))

structure Moving (F X : ℕ → ℂ → ℂ) (a₀ : ℕ → ℂ) (M : ℕ → ℝ)
    (h U : ℂ → ℂ) (C H : ℝ) (n : ℕ) : Prop where
  range : Range a₀ M C
  frames : ∀ᶠ i in atTop, Framed (F i) (a₀ i) (X i) (M i) H n
  base : h ∈ baseClass
  reference : Reference h U
  physical : ∀ z ∈ core, Joint (changes F a₀) z (h z)
  input : ∀ w ∈ sectionAt H, Tendsto (fun i => X i w) atTop (𝓝 (U w))

theorem moving_of_family (hf : CriticalInverse.Based h V) (hu : Reference h U)
    (b : BranchTransport.Family h V criticalValue (changes F a₀) G₀ Ω)
    (d : Range a₀ M C)
    (hs : ∀ᶠ i in atTop, Framed (F i) (a₀ i) (X i) (M i) H n) :
    Moving F X a₀ M h U C H n := by
  have ht : Tendsto M atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun r => ?_
    filter_upwards [d.room,d.grows.eventually (eventually_ge_atTop (r-C))] with i hi he
    linarith
  have hi := hs.mono fun _ hh => hh.data.1
  have hx := hs.mono fun _ hh => hh.data.2
  have hp := PetalLimit.from_normalized hf hu ht b hi hx
  exact ⟨d,hs,hf.base,hu,fun _ hz => SourceMotion.family_limit b (hf.contains (core_unit hz)),
    fun w hw => (hp.changes w hw.1).limit.eval (u := id) tendsto_id tendsto_const_nhds⟩

theorem Moving.system (d : Moving F X a₀ M h U C H n)
    (hm : n ≤ m) (hr : 2+330*(n:ℝ)-(m:ℝ) < C) :
    System (OutletSelectionLimit.shifted a₀ X) X (changes F a₀) U h core C H (330*n) m := by
  refine ⟨hr,by positivity,isClosed_closedBall,(TwistedDomains.univalent_base d.base).mono core_small,
    d.physical,d.reference.injective.mono (fun _ hz => hz.1.le),d.input,?_⟩
  intro w hw
  have he := (d.frames.and (d.range.grows.eventually (eventually_ge_atTop (20000*(n:ℝ))))).mono
    fun _ hi => hi.1.upper hw hi.2
  obtain ⟨i₀,he'⟩ := eventually_atTop.mp he
  choose! z hz hstep using he'
  refine ⟨z,(eventually_ge_atTop i₀).mono hz,?_⟩
  intro l hl
  filter_upwards [eventually_ge_atTop i₀,
    d.range.grows.eventually (eventually_ge_atTop (10000*((n:ℝ)+l)))] with i hi ht
  exact hstep i hi l (hm.trans hl) ht

end LeanLibrary.OutgoingPassage
