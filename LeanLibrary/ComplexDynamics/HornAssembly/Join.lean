module

public import LeanLibrary.ComplexDynamics.HornExterior.Result

/-! Joining the exterior analytic inverse to an ordinary partial horn. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornAssembly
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

variable {E₀ : ℂ → ℂ}

open scoped Classical in
def join (f g : ℂ → ℂ) (A : Set ℂ) := fun x => if x ∈ A then g x else f x

def onSheet (f g : ℂ → ℂ) (A D : Set ℂ) :=
  A ∪ {x | x ∈ interior D ∧ AnalyticAt ℂ f x ∧ join f g A =ᶠ[𝓝 x] f}

theorem right (hx : x ∈ A) : join f g A x = g x := by simp [join,hx]

theorem sheet_open (ho : IsOpen A) : IsOpen (onSheet f g A V) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  rcases hx with hx|⟨hv,ha,he⟩
  · exact mem_of_superset (ho.mem_nhds hx) subset_union_left
  filter_upwards [isOpen_interior.mem_nhds hv,ha.eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with y hy hy' he' using Or.inr ⟨hy,hy',he'⟩

theorem sheet_analytic (ho : IsOpen A) (ha : AnalyticOnNhd ℂ g A) :
    AnalyticOnNhd ℂ (join f g A) (onSheet f g A V) := by
  rintro x (hx|⟨_,hf,he⟩)
  · apply (ha _ hx).congr
    filter_upwards [ho.mem_nhds hx] with y hy using (right hy).symm
  exact hf.congr he.symm

theorem attach (p : Solves g Y A V U) :
    Solves (join f g A) Y (onSheet f g A S₀) V U :=
  ⟨p.analytic,fun _ hz => Or.inl (p.domain hz),
    fun _ hz => (right (p.domain hz)).trans (p.solves hz)⟩

theorem lift_model {W₀ : ℕ → Set ℂ}
    (d : Model F₁ D₀ f η u)
    (he : ∀ z ∈ target, ∀ᶠ p in AnalyticMotion.along (η z),
      join (F₁ p.1) (Y₁ p.1) (W₀ p.1) p.2 = F₁ p.1 p.2) :
    Model (fun i => join (F₁ i) (Y₁ i) (W₀ i))
      (fun i => onSheet (F₁ i) (Y₁ i) (W₀ i) (D₀ i)) f η u := by
  refine ⟨d.branch,d.equation,d.other,fun z hz => (d.converges z hz).replace (he z hz),?_⟩
  intro z hz
  obtain ⟨A,hA,hz',h⟩ := AnalyticMotion.unpack (x := η z)
    (P := fun i y => y ∈ D₀ i ∧ join (F₁ i) (Y₁ i) (W₀ i) y = F₁ i y)
    ((d.domain z hz).and (he z hz))
  filter_upwards [AnalyticMotion.index_limit.eventually h,
    AnalyticMotion.point_limit.eventually (hA.mem_nhds hz'),(d.converges z hz).regular]
      with p hp hv ha
  have hh := hA.mem_nhds (show p.2 ∈ A from hv)
  exact Or.inr ⟨mem_interior_iff_mem_nhds.mpr (mem_of_superset hh fun y hy => (hp y hy).1),
    ha,Eventually.mono hh fun y hy => (hp y hy).2⟩

end LeanLibrary.HornAssembly
