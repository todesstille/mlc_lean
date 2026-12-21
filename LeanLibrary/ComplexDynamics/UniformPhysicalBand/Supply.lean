module

public import LeanLibrary.ComplexDynamics.PhysicalBand.Result

/-! Joint uniform choice for physical charts and arbitrary rectangular tests. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.UniformPhysicalBand
open LeanLibrary.PhysicalBand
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

structure Setup (ε : ℝ) (d : Profile) (l : ℕ) (μ C δ R : ℝ)
    (L : (ℂ → ℂ) → ℂ → ℂ) (O T : Operator) : Prop where
  precise : Precise ε d l μ C δ L O T
  width : R ≤ μ
  choices : ∃ A : ℝ, Selection A (ConicalTravel.threshold d) R ε ∧
    UniformChildSlope.Bound T C δ A (1/256)

/-- First prescribe a requested compact size. Then choose the rectangle,
accuracy and loss. Only the radius depends on the minimum panel width. -/
theorem supply (K : ℝ) :
    ∃ R ≥ K, ∃ ε > 0, ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ M : ℝ,
      ∃ δ > 0, ∃ d L O T, Setup ε d l (max R M) C δ R L O T := by
  obtain ⟨J,D,S,h⟩ := UniformChildSlope.prescribe_fixed
    (by norm_num : (0:ℝ) < 1/256) (by norm_num)
  let A := ChildSlope.intercept (J+1) (1/256)
  obtain ⟨R,hR,ε,b⟩ := LogarithmicCover.select A (ConicalTravel.height D S J) K
  obtain ⟨C,hC,hc⟩ := h ε b.positive b.small
  refine ⟨R,hR,ε,b.positive,C,hC,?_⟩
  filter_upwards [hc] with l hl M
  obtain ⟨δ,hδ,d,hj,hρ,hd,hs,hp⟩ := hl (max R M)
  obtain ⟨L,O,T,e⟩ := CalibratedPanel.precise hp
  refine ⟨δ,hδ,d,L,O,T,e,le_max_left _ _,A,?_,?_⟩
  · rw [ConicalTravel.threshold,hd,hs,hj]
    exact b
  unfold A
  rw [← hj,← hρ]
  exact fun _ _ hb _ ha hf _ hi ht _ _ q _ hz => ChildSlope.signed_tilt e hb ha hf hi ht q hz

end LeanLibrary.UniformPhysicalBand
