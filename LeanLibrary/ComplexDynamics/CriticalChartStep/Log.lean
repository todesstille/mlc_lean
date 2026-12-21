module

public import LeanLibrary.ComplexDynamics.CriticalChartStep.Propagate

/-! CriticalChartStep — Log. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalChartStep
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

def clean (Y : ℂ → ℂ) (z : ℂ) := Y z / criticalValue ∈ slitPlane

def logarithm (s : ℂ) (Y : ℂ → ℂ) (z : ℂ) :=
  Complex.log (Y z / criticalValue) / ChildLift.factor s

theorem principal_analytic (hy : AnalyticAt ℂ Y z) (hc : clean Y z) :
    AnalyticAt ℂ (logarithm s Y) z :=
  ((hy.div_const).clog hc).div_const

theorem normalize (s : ℂ) (hy : Y 1 = criticalValue) : logarithm s Y 1 = 0 := by
  rw [logarithm,hy,div_self (by norm_num [criticalValue] : criticalValue ≠ 0),
    Complex.log_one,zero_div]

theorem principal_lift (hs : Sign s) (hy : AnalyticOnNhd ℂ Y A)
    (hh : ∀ z ∈ A, clean Y z) (hm : Y 1 = criticalValue) :
    Lift s A Y (logarithm s Y) := by
  refine ⟨hs,fun z hz => (principal_analytic (hy z hz) (hh z hz)).continuousAt.continuousWithinAt,
    ?_,normalize s hm⟩
  intro z hz
  change criticalValue * Complex.exp (ChildLift.factor s * (Complex.log
    (Y z / criticalValue) / ChildLift.factor s)) = _
  rw [mul_div_cancel₀ _ (ChildLift.nonzero hs),Complex.exp_log (slitPlane_ne_zero (hh z hz)),
    mul_div_cancel₀ _ (by norm_num [criticalValue] : criticalValue ≠ 0)]

theorem phase (hs : Sign s) (Y : ℂ → ℂ) (z : ℂ) :
    2 * Real.pi * s.re * (logarithm s Y z).re = (Y z / criticalValue).arg := by
  have he : ChildLift.factor s * logarithm s Y z = Complex.log (Y z / criticalValue) :=
    mul_div_cancel₀ _ (ChildLift.nonzero hs)
  have ht := congrArg Complex.im he
  rcases hs with rfl|rfl <;>
    simpa [ChildLift.factor,kappa,mul_re,mul_im,Complex.log_im] using ht

theorem narrow_log (hs : Sign s) (Y : ℂ → ℂ) (z : ℂ) : narrow (logarithm s Y z) := by
  have he := phase hs Y z
  have hu := Complex.arg_le_pi (Y z / criticalValue)
  have hl := Complex.neg_pi_lt_arg (Y z / criticalValue)
  apply abs_lt.mpr
  rcases hs with rfl|rfl <;> simp only [one_re,neg_re,mul_neg,mul_one,neg_mul] at he <;>
    constructor <;> nlinarith [Real.pi_pos]

theorem positive_log (hs : Sign s) (h : s.re * (Y z).im < 0) :
    0 < (logarithm s Y z).re := by
  have he := phase hs Y z
  have ht : s.re * (Y z / criticalValue).im > 0 := by
    norm_num [criticalValue,Complex.div_im,normSq_apply]
    linarith
  rcases hs with rfl|rfl
  · rw [one_re,one_mul] at ht
    have hu := Complex.arg_nonneg_iff.mpr ht.le
    have hn : (Y z / criticalValue).arg ≠ 0 :=
      fun h₀ => ht.ne' (Complex.arg_eq_zero_iff.mp h₀).2
    rw [one_re,mul_one] at he
    exact pos_of_mul_pos_right (lt_of_lt_of_eq (lt_of_le_of_ne hu (Ne.symm hn)) he.symm)
      (by positivity)
  rw [neg_re,one_re,neg_one_mul] at ht
  have hu := Complex.arg_neg_iff.mpr (neg_pos.mp ht)
  rw [neg_re,one_re,mul_neg,mul_one,neg_mul] at he
  exact pos_of_mul_pos_right (neg_neg_iff_pos.mp (he.trans_lt hu)) (by positivity)

end LeanLibrary.CriticalChartStep
