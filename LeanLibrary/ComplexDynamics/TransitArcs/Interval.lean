module

public import LeanLibrary.ComplexDynamics.TransitArcs.Landing

/-! TransitArcs — Interval. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitArcs

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

def interval : Set ℝ := Icc (1/2:ℝ) 2

def axis (x : ℝ) : ℂ := (x:ℂ)*I

theorem axis_cont : Continuous axis := by unfold axis;fun_prop

theorem axis_square (x : ℝ) : axis x ^ 2 = -((x:ℂ)^2) := by
  rw [axis,mul_pow,I_sq,mul_neg_one]

theorem axis_mem {x : ℝ} (hx : x ∈ interval) : axis x ∈ X := by
  have h₀ : (1:ℝ)/2 ≤ x := hx.1
  have h₁ : x ≤ 2 := hx.2
  have hp : 0 < x := by linarith
  have hl : 1/4 ≤ x^2 := by nlinarith
  have hu : x^2 ≤ 4 := by nlinarith
  have he : project (axis x) = ((4/x^2:ℝ):ℂ) := by
    rw [project,axis_square]
    push_cast;ring
  have hr : 1/20 < 4/x^2 := by rw [lt_div_iff₀ (by positivity)];linarith
  have hh : 4/x^2 < 27 := by rw [div_lt_iff₀ (by positivity)];linarith
  have hn : ‖project (axis x)‖ = 4/x^2 := by rw [he,Complex.norm_of_nonneg (by positivity)]
  refine ⟨mul_ne_zero (ofReal_ne_zero.mpr hp.ne') I_ne_zero,hn ▸ hr,?_,
    Or.inr ⟨by simp [axis,hp.ne'],by linarith⟩⟩
  rw [RepellingDomain.clear,he,ofReal_re,ofReal_im,abs_zero,mul_zero,add_zero]
  exact hh

def centerMark := Real.sqrt (8/27)
def tipMark := Real.sqrt (16/27)

theorem marked :
    centerMark ∈ interval ∧ tipMark ∈ interval ∧ centerMark < tipMark ∧ tipMark < 2 := by
  unfold centerMark tipMark interval
  simp only [mem_Icc,Real.sqrt_lt_sqrt_iff (by norm_num : (0:ℝ) ≤ 8/27),
    Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 8/27),
    Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 16/27),Real.sqrt_le_iff,
    Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)]
  norm_num

theorem marks_sq :
    axis centerMark ^ 2 = -8/27 ∧ axis tipMark ^ 2 = -16/27 ∧ axis 2 ^ 2 = -4 := by
  simp only [axis_square,centerMark,tipMark,← ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8/27),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 16/27)]
  push_cast;norm_num

end LeanLibrary.TransitArcs
