module

public import LeanLibrary.ComplexDynamics.HornAssembly.Join

/-! HornAssembly — Compare. -/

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

variable {S₁ : ℕ → Set ℂ} {E₁ : ℕ → ℂ → ℂ}

structure Outside (F₀ : ℕ → ℂ → ℂ) (a₀ : ℕ → ℂ) (s : ℂ)
    (U₀ : ℕ → ℂ → ℂ) (M : ℕ → ℝ) (Y₁ E₁ : ℕ → ℂ → ℂ)
    (S₁ : ℕ → Set ℂ) (x : ℂ) : Prop where
  sign : Sign s
  normal : ∀ᶠ i in atTop, NormalizedTransit.Normalized (F₀ i) (a₀ i) (M i) (U₀ i)
  center : Joint E₁ 0 x
  comparison : ∀ ε > 0, ∀ᶠ i in atTop, ∀ y ∈ S₁ i,
    y ∈ E₁ i '' ball (0:ℂ) ε ∨
      Window (F₀ i) (a₀ i) s (U₀ i) (M i) (M i / 3) y (Y₁ i y)

/-- An ordinary bounded section formula locally, with no prescribed
representative, no uniform time in z and no extension near the missing zero. -/
def Local (F₀ : ℕ → ℂ → ℂ) (a₀ : ℕ → ℂ) (s : ℂ)
    (U₀ : ℕ → ℂ → ℂ) (M : ℕ → ℝ) (F₁ : ℕ → ℂ → ℂ) (z : ℂ) :=
  ∀ᶠ p in AnalyticMotion.along z, Window (F₀ p.1) (a₀ p.1) s (U₀ p.1)
    (M p.1) (M p.1/3) p.2 (F₁ p.1 p.2)

theorem Outside.agree (b : Outside F₀ a₀ s U₀ M Y₁ E₁ S₁ x)
    (h : Local F₀ a₀ s U₀ M F₁ z) (hne : z ≠ x) :
    ∀ᶠ p in AnalyticMotion.along z,
      join (F₁ p.1) (Y₁ p.1) (S₁ p.1) p.2 = F₁ p.1 p.2 := by
  obtain ⟨A,B,hA,hB,hz,hx',hd⟩ := t2_separation hne
  obtain ⟨V,hV,hv,hf⟩ := AnalyticMotion.unpack (x := 0)
    (P := fun i y => E₁ i y ∈ B) (b.center.eventually (hB.mem_nhds hx'))
  obtain ⟨ε,he,hi⟩ := Metric.isOpen_iff.mp hV _ hv
  filter_upwards [AnalyticMotion.index_limit.eventually (b.comparison ε he),
    AnalyticMotion.index_limit.eventually b.normal,AnalyticMotion.index_limit.eventually hf,
    AnalyticMotion.point_limit.eventually (hA.mem_nhds hz),h] with p hp hn hg ha hw
  by_cases hx : p.2 ∈ S₁ p.1
  · rw [right hx]
    rcases hp _ hx with ⟨y,hy,hy'⟩|hu
    · have hh := hg _ (hi hy)
      rw [hy'] at hh
      exact False.elim (Set.disjoint_left.mp hd ha hh)
    exact HornExterior.unique hn b.sign (by linarith) hu hw
  simp [join,hx]

end LeanLibrary.HornAssembly
