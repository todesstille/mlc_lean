module

public import LeanLibrary.ComplexDynamics.UniformChildSlope.Choice

/-! UniformChildSlope — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.UniformChildSlope
open LeanLibrary.ChildSlope
open LeanLibrary.PassageLog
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

def Bound (T : Operator) (C δ A ρ : ℝ) : Prop :=
  ∀ h V, CriticalInverse.Based h V → ∀ a ∈ ball (0:ℂ) δ, LiftSeam.sector a →
    ∀ i, Sign i → |a⁻¹.im| ≤ ρ*|a⁻¹.re| →
    ∀ s Y, Lift s (band (|a⁻¹.re|-C+1)) (surface T h V a i) Y →
      ∀ z ∈ band (|a⁻¹.re|-C+1), |(Y z).re| ≤ A + 4*ρ*|(Y z).im|

theorem operators (hρ : 0 < ρ) (hr : ρ ≤ 1/32) :
    ∃ A : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ allowance →
      ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ M : ℝ, ∃ δ > 0, ∃ d L O T,
        Precise ε d l M C δ L O T ∧ Bound T C δ A ρ := by
  obtain ⟨J,hJ⟩ := prescribe hρ hr
  refine ⟨intercept (J+1) ρ,?_⟩
  intro ε hp he
  obtain ⟨C,hC,h⟩ := hJ ε hp he
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl M
  obtain ⟨δ,hδ,d,heq,hrho,hd⟩ := hl M
  obtain ⟨L,O,T,e⟩ := precise hd
  refine ⟨δ,hδ,d,L,O,T,e,?_⟩
  rw [← heq,← hrho]
  exact fun _ _ hb _ ha hf _ hi ht _ _ q _ hz => signed_tilt e hb ha hf hi ht q hz

theorem Bound.narrow (b : Bound T C δ H ρ)
    (hb : CriticalInverse.Based h V) (ha : a ∈ ball (0:ℂ) δ) (hf : LiftSeam.sector a)
    (hi : Sign i) (ht : |a⁻¹.im| ≤ ρ*|a⁻¹.re|)
    (q : Lift s (band (|a⁻¹.re|-C+1)) (surface T h V a i) Y)
    (hz : z ∈ band (|a⁻¹.re|-C+1))
    (hk : 4*ρ < K) (hw : (H+R)/(K-4*ρ) ≤ |(Y z).im|) :
    |(Y z).re| + R ≤ K*|(Y z).im| := by
  have hh := (div_le_iff₀ (sub_pos.mpr hk)).mp hw
  linarith [b _ _ hb _ ha hf _ hi ht _ _ q _ hz]

end LeanLibrary.UniformChildSlope
