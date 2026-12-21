module

public import LeanLibrary.ComplexDynamics.MarkedHorn.Stop

/-! Pre-petals via the marked penultimate value (Kapiamba, 3.10, 4.1 and 4.14). -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedHorn
open LeanLibrary.HornAssembly
open LeanLibrary.HornExterior
open LeanLibrary.HighSheetLimit
open LeanLibrary.HornEntrance
open LeanLibrary.PrepetalTube
open LeanLibrary.ConicalTube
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

variable {m₀ : ℕ → ℕ} {E₀ : ℂ → ℂ} {A₀ : ℝ} {S₁ : ℕ → Set ℂ} {E₁ : ℕ → ℂ → ℂ}

/-- The selected preimage lives on a set of Fatou parameters.
The boundary mark b need not be a point of S₀. -/
structure Last (F g j : ℂ → ℂ) (S₀ A : Set ℂ) (b : ℂ) (r : ℝ) : Prop where
  branch : Solves F g S₀ A j
  near : MapsTo j A (ball b r)

theorem Last.chart (p : Last f g j S₀ A b r) (c : Chart g A) (d : Disk E₀ b r) :
    Chart (E₀ ∘ j) A := by
  refine ⟨c.domain,fun z hz => (d.analytic _ (p.near hz)).comp
    (p.branch.analytic _ hz), d.injective.comp ?_ p.near⟩
  intro z hz w hw he
  exact c.injective hz hw ((p.branch.solves hz).symm.trans
    ((congrArg f he).trans (p.branch.solves hw)))

theorem Last.orbit (p : Last f g j S₀ A b r) (d : Stops s f U S₀ n B r K b E₀)
    (hz : z ∈ A) :
    ∃ w ∈ interior (band B), B-K ≤ w.re ∧ liftPoint s w = (E₀ ∘ j) z ∧
      follows f S₀ (n+1) (U w) ∧ f^[n+1] (U w) = g z := by
  obtain ⟨w,hw,hk,hl,hf,he⟩ := d.access _ (p.near hz)
  refine ⟨w,hw,hk,hl,?_,?_⟩
  · intro l h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with h'|h'
    · rw [h',he]; exact p.branch.domain hz
    exact hf _ h'
  rw [iterate_succ_apply',he]
  exact p.branch.solves hz

theorem image_open (c : Chart g A) : IsOpen (g '' A) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  filter_upwards [(c.inverse hx).2] with z hz using ⟨_,hz.1,hz.2⟩

theorem eval (c : Chart g A) (hz : z ∈ A) :
    readOn s g A (g z) = liftPoint s z := by
  rw [readOn,comp_apply,c.injective.leftInvOn_invFunOn hz]

/-- Pull back any analytic logarithmic lift. No horizontal translation of the
marked preimage, and no global univalence of the input parameterization. -/
theorem pullback (c : Chart E₀ A) (hz : AnalyticOnNhd ℂ Z V)
    (hd : MapsTo Z V A) (he : EqOn (liftPoint s ∘ Z) Y V) :
    Solves (readOn s E₀ A) Y (E₀ '' A) V (E₀ ∘ Z) := by
  refine ⟨fun z h => (c.analytic _ (hd h)).comp (hz _ h),
    fun z h => mem_image_of_mem E₀ (hd h),fun z h => ?_⟩
  exact (eval c (hd h)).trans (he h)

def logAt (g : ℂ → ℂ) (A : Set ℂ) (f : ℂ → ℂ) :=
  invFunOn g A ∘ (f ∘ PrepetalCore.next)

/-- On the exterior the inverse chart recovers the *specified* logarithm. -/
theorem logAt_eq (c : Chart g A) (hz : Z (PrepetalCore.next z) ∈ A)
    (he : f (PrepetalCore.next z) = g (Z (PrepetalCore.next z))) :
    logAt g A f z = Z (PrepetalCore.next z) := by
  rw [logAt,comp_apply,comp_apply,he,c.injective.leftInvOn_invFunOn hz]

theorem Last.extend (p : Last h g j S₀ A b r) (d : Disk E₀ b r)
    (q : Exit s P R Y f g V) (hf : AnalyticOnNhd ℂ f (band P))
    {D' : Set ℂ} (ha : IsOpen A) (hi : A ⊆ V) (ht : D' ⊆ endSet R (P-1))
    (hm : MapsTo (f ∘ PrepetalCore.next) D' (g '' A)) :
    let E := E₀ ∘ j
    IsOpen (E '' A) ∧ AnalyticOnNhd ℂ (readOn s E A) (E '' A) ∧
    Solves (readOn s E A) (Y ∘ PrepetalCore.next) (E '' A) D' (E ∘ logAt g V f) := by
  intro E
  have c := q.chart
  have hc : Chart E A := p.chart ⟨ha,c.analytic.mono hi,c.injective.mono hi⟩ d
  refine ⟨image_open hc,read_analytic hc,pullback hc ?_ ?_ (fun _ hz => q.reading (ht hz))⟩
  · intro z hz
    have hu := (hf _ (PrepetalCone.step (ht hz).1)).comp
      (f := PrepetalCore.next) analytic_next
    have hv : AnalyticAt ℂ (invFunOn g V) ((f ∘ PrepetalCore.next) z) := by
      obtain ⟨w,hw,he⟩ := hm hz
      rw [← he]; exact (c.inverse (hi hw)).1
    exact hv.comp hu
  intro z hz
  obtain ⟨w,hw,he⟩ := hm hz
  rw [logAt,comp_apply,← he,c.injective.leftInvOn_invFunOn (hi hw)]
  exact hw

end LeanLibrary.MarkedHorn
