module

public import LeanLibrary.ComplexDynamics.LowerHornLimit.Tube

/-! LowerHornLimit — Limits. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LowerHornLimit
open LeanLibrary.MovingHornLog LeanLibrary.LowerHornClock LeanLibrary.TransportWinding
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
variable {p q : ℕ → ℂ}

theorem kept (d : Moving F G₀ a₀ M h U C H n)
    (b : Limit (OutletSelectionLimit.shifted a₀ G₀) g C)
    (hv : ∀ᶠ i in atTop, Visit (F i) (a₀ i) s (G₀ i) (X i) w n l (p i))
    (hu : Tendsto (fun i => G₀ i w) atTop (𝓝 (U w)))
    (hx : x ∈ outlet C) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (hp : Tendsto (p ∘ σ) atTop (𝓝 x)) :
    OutgoingRigidity.follows h OutgoingPassage.core l (g x) (U w) := by
  apply OutgoingTrace.limit_follows (G := OutgoingPassage.changes F a₀ ∘ σ)
    isClosed_closedBall _ _ ((b.joint _ hx).eval hσ hp) (hu.comp hσ)
  · intro y hy
    exact JointTransit.joint (f := OutgoingPassage.changes F a₀ ∘ σ)
      (fun _ ht => (d.physical _ hy).eval hσ ht)
  exact (hσ.eventually hv).mono fun _ hi => hi.orbit

theorem location (d : Moving F G₀ a₀ M h U C H n)
    (b : Limit (OutletSelectionLimit.shifted a₀ G₀) g C) (hg : Chart g C)
    (hv : ∀ᶠ i in atTop, Visit (F i) (a₀ i) s (G₀ i) (X i) w n l (p i))
    (hu : Tendsto (fun i => G₀ i w) atTop (𝓝 (U w))) (hc : tube n l w ⊆ outlet C) :
    ∃ x ∈ tube n l w, Tendsto p atTop (𝓝 x) ∧
      OutgoingRigidity.follows h OutgoingPassage.core l (g x) (U w) := by
  have hk : IsCompact (tube n l w) := isCompact_closedBall _ _
  have hm := hv.mono fun _ hi => hi.inside
  obtain ⟨x,hx,σ,hσ,hp⟩ := hk.tendsto_subseq' hm.frequently
  have he := kept d b hv hu (hc hx) hσ.tendsto_atTop hp
  refine ⟨x,hx,?_,he⟩
  by_contra hn
  obtain ⟨V,hV,hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨y,hy,t,ht,hq⟩ :=
    (hk.inter_right (isOpen_interior (s := V)).isClosed_compl).tendsto_subseq' (x := p)
      ((hf.and_eventually hm).mono fun _ hz => ⟨hz.2,fun hx' => hz.1 (interior_subset hx')⟩)
  have he' := kept d b hv hu (hc hy.1) ht.tendsto_atTop hq
  have hi := (TwistedDomains.univalent_base d.base).mono core_small
  have hz := hg.injective (hc hy.1) (hc hx) (he'.unique he hi)
  exact hy.2 (by rw [hz];exact mem_interior_iff_mem_nhds.mpr hV)

theorem read_visit (d : Moving F G₀ a₀ M h U C H n)
    (b : Limit (OutletSelectionLimit.shifted a₀ G₀) g C) (hg : Chart g C)
    (hv : ∀ᶠ i in atTop, Visit (F i) (a₀ i) s (G₀ i) (X i) w n l (p i))
    (hs : Sign s) (hz : Tendsto (fun i => X i w) atTop (𝓝 c))
    (hx : x ∈ outlet C) (hp : Tendsto p atTop (𝓝 x)) :
    Tendsto (fun i => X i (p i+(a₀ i)⁻¹)) atTop
      (𝓝 (c - cost h l (g x) / ChildLift.factor s)) := by
  have ht := travel_limit (q := fun i => G₀ i w) d
    ((b.joint _ hx).eval (u := id) tendsto_id hp)
    (d.omits b hg hx).1 (hv.mono fun _ hi => hi.orbit)
  apply (hz.sub (ht.div_const (ChildLift.factor s))).congr'
  filter_upwards [hv] with i hi
  simp only [id_eq,OutletSelectionLimit.shifted]
  rw [← hi.reading,mul_div_cancel_left₀ _ (ChildLift.nonzero hs),sub_sub_cancel]

end LeanLibrary.LowerHornLimit
