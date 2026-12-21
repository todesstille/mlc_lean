module

public import LeanLibrary.ComplexDynamics.LogarithmicCover.Locate

/-! LogarithmicCover — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LogarithmicCover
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

theorem calibrated_tests {A : ℝ} (b : Selection A H R ε)
    (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hf : LiftSeam.sector a) (hi : Sign i)
    (hw : R ≤ μ+1) (hs : Sign s) :
    let Y := surface T h V a i
    R ≤ |a⁻¹.re|-C+1 ∧ AnalyticOnNhd ℂ Y (band (|a⁻¹.re|-C+1)) ∧
      Y 1 = criticalValue ∧ (∀ z ∈ box R R, clean Y z) ∧ s.re * (Y (witness s + 1)).im < 0 := by
  have hR : 2 ≤ R := by linarith [b.size]
  dsimp only [surface]
  split_ifs with hp
  · have hu : 0 ≤ a⁻¹.re := by rw [inv_re];exact div_nonneg hp.le (normSq_nonneg _)
    rw [abs_of_nonneg hu]
    have hr : |a.im| ≤ a.re := by simpa [abs_of_pos hp] using hf.2
    obtain ⟨_,h,c⟩ := e.base hb ha hf.1 hr hi
    exact ⟨by linarith,c.analytic,c.mark,
      (e.approx hb ha hf.1 hr hi hR b.size hw b.small b.accuracy).tests hs⟩
  have ha' : angleMirror a ∈ ball (0:ℂ) δ := by simpa [angleMirror] using ha
  have hn : angleMirror a ≠ 0 := by simp [angleMirror,hf.1]
  have hr : |(angleMirror a).im| ≤ (angleMirror a).re := by
    simpa [angleMirror,abs_of_nonpos (not_lt.mp hp)] using hf.2
  have hu : a⁻¹.re ≤ 0 := by rw [inv_re];exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (normSq_nonneg _)
  rw [abs_of_nonpos hu,← mirror_reciprocal]
  obtain ⟨_,hm,c⟩ := e.base (mirror_based hb) ha' hn hr hi
  obtain ⟨hsl,hpos⟩ := (e.approx (mirror_based hb) ha' hn hr hi hR b.size hw
    b.small b.accuracy).tests (flip_sign hs)
  exact ⟨by linarith,mirror_analytic c.analytic,flipped_mark c.mark,
    fun _ hx => flipped_clean (hsl _ (conj_box hx)),flipped_anchor hs hpos⟩

theorem on_band {A : ℝ} (b : Selection A H R ε)
    (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hf : LiftSeam.sector a) (hi : Sign i) (hw : R ≤ μ+1)
    (t : UniformChildSlope.Bound T C δ A (1/256))
    (ht : |a⁻¹.im| ≤ (1/256)*|a⁻¹.re|)
    (q : Lift s (band (|a⁻¹.re|-C+1)) (surface T h V a i) Y) :
    Located s (|a⁻¹.re|-C+1) R H Y := by
  obtain ⟨hP,hc,hm,hu,hx⟩ := calibrated_tests b e hb ha hf hi hw q.sign
  exact locate b q (signed_decay e hb ha hf hi) (t _ _ hb _ ha hf _ hi ht _ _ q)
    hP hc hm hu hx

end LeanLibrary.LogarithmicCover
