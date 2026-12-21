module

public import LeanLibrary.ComplexDynamics.HornAssembly.Outer

/-! HornAssembly — Result. -/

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

theorem Outside.complete (b : Outside F₀ a₀ s U₀ M Y₁ E₁ S₁ x)
    (d : Model F₁ D₀ f η u) (hu : Reference h u)
    (hc : ∀ z ∈ target, Local F₀ a₀ s U₀ M F₁ (η z))
    (hn : ∀ z ∈ target, η z ≠ x)
    (hm : ∀ z ∈ interior target, Moves U₁ u z)
    (hr : 2 ≤ R) (hw : Tendsto M₁ atTop atTop)
    (ho : ∀ᶠ i in atTop, IsOpen (S₁ i) ∧ AnalyticOnNhd ℂ (Y₁ i) (S₁ i))
    (ht : ∀ᶠ i in atTop, Solves (Y₁ i) (nextAt U₁ i) (S₁ i) (endSet R (M₁ i)) (X i))
    (hy : Tendsto (fun i => X i (pin R)) atTop (𝓝 (η (pin R)))) :
    let F := fun i => join (F₁ i) (Y₁ i) (S₁ i)
    let D := fun i => onSheet (F₁ i) (Y₁ i) (S₁ i) (D₀ i)
    let W := sewn R F η U₁ X
    Model F D f η u ∧
      ∀ᶠ i in atTop, IsOpen (D i) ∧ AnalyticOnNhd ℂ (F i) (D i) ∧
        Solves (F i) (nextAt U₁ i) (D i) (band (M₁ i)) (W i) ∧
        (∀ z ∈ PrepetalCollar.core R, W i =ᶠ[𝓝 z] PrepetalCore.center F η U₁ i) ∧
        (∀ z ∈ endSet R (M₁ i), W i =ᶠ[𝓝 z] X i) := by
  intro F D W
  have he : Model F D f η u := lift_model d (fun z hz => b.agree (hc _ hz) (hn _ hz))
  refine ⟨he,?_⟩
  have hh := he.complete hu hm hr hw (ht.mono fun _ h => attach h) hy
  filter_upwards [hh,ho] with i hi hi'
  exact ⟨sheet_open hi'.1,sheet_analytic hi'.1 hi'.2,hi⟩

end LeanLibrary.HornAssembly
