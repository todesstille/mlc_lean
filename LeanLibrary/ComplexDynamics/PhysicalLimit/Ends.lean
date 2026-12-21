module

public import LeanLibrary.ComplexDynamics.PhysicalLimit.Hurwitz

/-! PhysicalLimit — Ends. -/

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

def RepresentsOn (F X Y₀ : ℕ → ℂ → ℂ) (M : ℕ → ℝ) (H : ℝ) :=
  ∀ᶠ i in atTop, MapsTo (X i) (band (M i)) (CriticalUnion.cover H) ∧
    EqOn (Y₀ i) (F i ∘ X i) (band (M i))

theorem RepresentsOn.incoming (e : RepresentsOn F X Y₀ M H)
    (ht : Tendsto M atTop atTop) (d : Reading X U Z s target) (hu : InjOn U target)
    (hf : ∀ z ∈ CriticalUnion.cover H, Moves F f z) (hx : x ∈ interior target) :
    Z x ∈ CriticalUnion.cover H ∧ Moves Y₀ (f ∘ Z) x := by
  apply compose d hu hx hf
  have he : ∀ᶠ z in 𝓝 x, z.re < x.re+1 :=
    continuous_re.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [index_limit.eventually e,point_limit.eventually
    (mem_interior_iff_mem_nhds.mp hx),point_limit.eventually he,
    index_limit.eventually (ht.eventually (eventually_ge_atTop (x.re+1)))] with p hp hv hh hb
  have hc : p.2 ∈ band (M p.1) := ⟨hv,hh.le.trans hb⟩
  exact ⟨hp.1 hc,hp.2 hc⟩

theorem RepresentsOn.outgoing (e : RepresentsOn F X Y₀ M H)
    (ht : Range a₀ M C) (d : Reading (OutletSelectionLimit.shifted a₀ X) U Z s (outlet C))
    (hu : InjOn U (outlet C)) (hf : ∀ z ∈ CriticalUnion.cover H, Moves F f z)
    (hx : x ∈ outlet C) :
    Z x ∈ CriticalUnion.cover H ∧ Moves (OutletSelectionLimit.shifted a₀ Y₀) (f ∘ Z) x := by
  apply compose d hu ((outlet_open C).interior_eq.symm ▸ hx) hf
  obtain ⟨j,hj,_⟩ := slice_room hx
  filter_upwards [index_limit.eventually e,point_limit.eventually ((slice_open C j).eventually_mem hj),
    index_limit.eventually (ht.slices j)] with p hp hv hb
  exact ⟨hp.1 (hb hv),hp.2 (hb hv)⟩

structure Ends (a₀ : ℕ → ℂ) (Y₀ : ℕ → ℂ → ℂ) (C : ℝ) (f Z W : ℂ → ℂ) (H : ℝ) : Prop where
  incoming : ∀ w ∈ interior target,
    Z w ∈ CriticalUnion.cover H ∧ Moves Y₀ (f ∘ Z) w
  outgoing : ∀ w ∈ outlet C,
    W w ∈ CriticalUnion.cover H ∧ Moves (OutletSelectionLimit.shifted a₀ Y₀) (f ∘ W) w
  mark : (f ∘ Z) 1 = criticalValue

end LeanLibrary.PhysicalLimit
