module

public import LeanLibrary.ComplexDynamics.ConicalTube.Pair

/-! ConicalTube — Chart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConicalTube
open LeanLibrary.PrepetalCone LeanLibrary.ConeCoincidence
open LeanLibrary.PassageLog LeanLibrary.PassageCrossing
open LeanLibrary.PrepetalCore
open LeanLibrary.SelectedInverse LeanLibrary.PrepetalCollar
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

variable {D₀ : ℕ → Set ℂ} {X Y₁ : ℕ → ℂ → ℂ} {u η : ℂ → ℂ}

variable {A₀ : ℝ}

def tube (s : ℂ) (H A₀ : ℝ) (A : Set ℂ) :=
  face s (ceilingHeight H (A₀+3)) ∩ thickening 1 A

def Narrow (A : Set ℂ) (A₀ : ℝ) :=
  ∀ z ∈ A, ∀ w ∈ A, |z.re-w.re| ≤ A₀ + |z.im-w.im|/64

theorem Narrow.enlarge (h : Narrow A A₀) : Narrow (thickening 1 A) (A₀+3) := by
  intro z hz w hw
  obtain ⟨x,hx,hz⟩ := mem_thickening_iff.mp hz
  obtain ⟨y,hy,hw⟩ := mem_thickening_iff.mp hw
  rw [dist_eq_norm] at hz hw
  have aux {x z : ℂ} (ht : ‖z-x‖ < 1) :
      (-1 ≤ z.re-x.re ∧ z.re-x.re ≤ 1) ∧ (-1 ≤ z.im-x.im ∧ z.im-x.im ≤ 1) := by
    simpa only [sub_re,sub_im] using And.intro
      (abs_le.mp ((abs_re_le_norm _).trans ht.le)) (abs_le.mp ((abs_im_le_norm _).trans ht.le))
  have ha := aux hz
  have hb := aux hw
  have hd : |x.im-y.im| ≤ |z.im-w.im|+2 := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (z.im-w.im),neg_le_abs (z.im-w.im)]
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (h x hx y hy)).1,(abs_le.mp (h x hx y hy)).2]

structure Chart (f : ℂ → ℂ) (A : Set ℂ) : Prop where
  domain : IsOpen A
  analytic : AnalyticOnNhd ℂ f A
  injective : InjOn f A

theorem Chart.inverse (b : Chart f A) (hx : x ∈ A) :
    AnalyticAt ℂ (invFunOn f A) (f x) ∧
    ∀ᶠ z in 𝓝 (f x), invFunOn f A z ∈ A ∧ f (invFunOn f A z) = z := by
  have ha := b.analytic _ hx
  have ho := b.domain.mem_nhds hx
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp ⟨A,ho,b.injective⟩
  obtain ⟨g,hg⟩ := MultiplierRegularity.coordinate_of_regular ha hd
  have hv : ∀ᶠ z in 𝓝 (f x), g z ∈ A := hg.inverse.continuousAt.eventually
    (by rw [hg.left.self_of_nhds];exact ho)
  have he : g =ᶠ[𝓝 (f x)] invFunOn f A := by
    filter_upwards [hv,hg.right] with z hz h'
    have hh := b.injective.leftInvOn_invFunOn hz
    rwa [h',eq_comm] at hh
  refine ⟨hg.inverse.congr he,?_⟩
  filter_upwards [he,hv,hg.right] with z hz h' h'' using by rw [← hz]; exact ⟨h',h''⟩

theorem Rigid.chart (d : Rigid h a U B H J)
    (c : MarkedCut.Clear h a B U) (p : CriticalInverse.Principal h V G)
    (hp : 0 ≤ A₀) (hb : widthNeeded J (A₀+3) ≤ B) (hs : Sign s) (ha : Narrow A A₀) :
    Chart (joint h a G U H) (tube s H A₀ A) := by
  have hh {z : ℂ} (hz : z ∈ tube s H A₀ A) : z ∈ CriticalUnion.high H := by
    have hu := face_high hs hz.1
    exact lt_of_le_of_lt (add_le_add_left (show H ≤ ceilingHeight H (A₀+3) by
      unfold ceilingHeight;linarith [d.high]) _) hu
  refine ⟨(face_open s _).inter isOpen_thickening,fun z hz =>
    CriticalUnion.analytic d.room c p _ (.inr (hh hz)),?_⟩
  intro z hz w hw he
  rw [high_value d.room c p (hh hz),high_value d.room c p (hh hw)] at he
  exact d.pair (by positivity) hb hs hz.1 hw.1 (ha.enlarge _ hz.2 _ hw.2) he

end LeanLibrary.ConicalTube
