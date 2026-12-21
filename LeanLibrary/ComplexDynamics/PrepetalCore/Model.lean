module

public import LeanLibrary.ComplexDynamics.PrepetalCore.Shift

/-! PrepetalCore — Model. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrepetalCore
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

/-- The maps F₁ here are the full daughters, not their IS restrictions.
Only the values along the limiting pre-petal are used, as in 2.12 and 3.10. -/
structure Model (F₁ : ℕ → ℂ → ℂ) (D₀ : ℕ → Set ℂ) (f η u : ℂ → ℂ) : Prop where
  branch : ∀ z ∈ target, AnalyticAt ℂ η z
  equation : ∀ z ∈ target, ∀ᶠ t in 𝓝 z, f (η t) = u (next t)
  other : ∀ z ∈ target, η z ≠ u z
  converges : ∀ z ∈ target, Moves F₁ f (η z)
  domain : ∀ z ∈ target, ∀ᶠ p in AnalyticMotion.along (η z), p.2 ∈ D₀ p.1

def center (F₁ : ℕ → ℂ → ℂ) (η : ℂ → ℂ) (U₁ : ℕ → ℂ → ℂ) :=
  pick F₁ η (nextAt U₁)

theorem Model.regular (d : Model F₁ D₀ f η u) (hu : Reference h u)
    (hm : ∀ z ∈ interior target, Moves U₁ u z)
    (hz : z ∈ target) : SelectedInverse.Regular F₁ (nextAt U₁) f (u ∘ next) η z := by
  have he := d.equation _ hz
  exact ⟨d.converges _ hz,derivative (d.converges _ hz).analytic (d.branch _ hz) he hu hz,
    (hm _ (interior_next hz)).comp (AnalyticMotion.stationary analytic_next),
    (d.branch _ hz).continuousAt,he⟩

theorem Model.core (d : Model F₁ D₀ f η u) (hu : Reference h u)
    (hm : ∀ z ∈ interior target, Moves U₁ u z)
    {K : Set ℂ} (hk : IsCompact K) (hi : K ⊆ target) :
    ∀ᶠ i in atTop, Solves (F₁ i) (nextAt U₁ i) (D₀ i) K (center F₁ η U₁ i) ∧
      ∀ z ∈ K, deriv (F₁ i) (center F₁ η U₁ i z) ≠ 0 := by
  have ha := persist (D := fun i z => z ∈ D₀ i) hk
    (fun z hz => d.regular hu hm (hi hz)) (fun z hz => d.domain z (hi hz))
  filter_upwards [ha] with i h
  exact ⟨⟨fun _ hz => (h _ hz).2.1,fun _ hz => (h _ hz).1,fun _ hz => (h _ hz).2.2.1⟩,
    fun _ hz => (h _ hz).2.2.2⟩

/-- On any marked compact the selected sheet stays distinct from the ordinary one.
The convergence of the ordinary chart may be relative at the left edge. -/
theorem Model.apart (d : Model F₁ D₀ f η u) (hu : Reference h u)
    (hm : ∀ z ∈ interior target, Moves U₁ u z)
    {K : Set ℂ} (hk : IsCompact K) (hi : K ⊆ target)
    (hb : ∀ z ∈ K, Joint U₁ z (u z)) :
    ∀ᶠ i in atTop, ∀ z ∈ K, center F₁ η U₁ i z ≠ U₁ i z := by
  apply AnalyticMotion.compact (P := fun i z => center F₁ η U₁ i z ≠ U₁ i z) hk
  intro z hz
  have hc := (d.regular hu hm (hi hz)).motion.limit
  have he := (Tendsto.sub hc (hb _ hz)).eventually (eventually_ne_nhds
    (sub_ne_zero.mpr (d.other _ (hi hz))))
  exact he.mono fun _ h => sub_ne_zero.mp h

end LeanLibrary.PrepetalCore
