module

public import LeanLibrary.ComplexDynamics.ChildSlope.Tilt

/-! ChildSlope — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChildSlope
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

theorem signed_tilt (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hf : LiftSeam.sector a) (hi : Sign i)
    (ht : |a⁻¹.im| ≤ d.ρ*|a⁻¹.re|)
    (q : Lift s (band (|a⁻¹.re|-C+1)) (surface T h V a i) Y) (hz : z ∈ band (|a⁻¹.re|-C+1)) :
    |(Y z).re| ≤ intercept (d.J+1) d.ρ + 4*d.ρ*|(Y z).im| := by
  by_cases hp : 0 < a.re
  · have hh : 0 ≤ a⁻¹.re := by rw [inv_re];exact div_nonneg hp.le (normSq_nonneg _)
    rw [abs_of_nonneg hh] at ht q hz
    rw [surface,ite_eq_left hp] at q
    exact precise_tilt e hb ha hf.1 (by simpa [abs_of_pos hp] using hf.2) hi ht q hz
  have ha' : angleMirror a ∈ ball (0:ℂ) δ := by simpa [angleMirror] using ha
  have hn : angleMirror a ≠ 0 := by simp [angleMirror,hf.1]
  have hr : |(angleMirror a).im| ≤ (angleMirror a).re := by
    simpa [angleMirror,abs_of_nonpos (not_lt.mp hp)] using hf.2
  have hh : a⁻¹.re ≤ 0 := by rw [inv_re];exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (normSq_nonneg _)
  rw [abs_of_nonpos hh,← mirror_reciprocal] at ht q hz
  rw [surface,ite_eq_right hp] at q
  have hq := q
  have hs := flip_sign q.sign
  rw [← neg_neg s] at hq
  have hv := reflected_lift hq hs
  rw [mirror_twice] at hv
  have he : (angleMirror a)⁻¹.im = a⁻¹.im := by simp [angleMirror,neg_div]
  have ht' := precise_tilt e (mirror_based hb) ha' hn hr hi (by rw [he];exact ht)
    hv (conj_band hz)
  simpa [mirror] using ht'

end LeanLibrary.ChildSlope
