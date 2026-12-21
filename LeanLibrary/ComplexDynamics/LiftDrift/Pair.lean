module

public import LeanLibrary.ComplexDynamics.LiftDrift.Isolated

/-! Two consecutive poles have exactly the same drift coefficient. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftDrift

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

/-- Only two adjacent poles may be close relative to the period. -/
def corridor (a w : ℂ) : Prop :=
  ∀ n : ℤ, n ≠ 0 → n ≠ 1 → 1 ≤ 32*‖a‖*‖w-(n:ℂ)/a‖

theorem error_period (h : ℂ → ℂ) (ha : a ≠ 0) (w : ℂ) :
    error (liftMap h a) (w-a⁻¹) = error (liftMap h a) w := by
  have he := period ha (fixedPt h a) (w-a⁻¹)
  rw [sub_add_cancel] at he
  unfold error liftMap
  rw [← he]
  ring

theorem corridor.first (hc : corridor a w) (hf : 1 ≤ 32*‖a‖*‖w-a⁻¹‖) : isolated a w := by
  intro n hn
  by_cases he : n = 1
  · simpa [he] using hf
  exact hc n hn he

theorem corridor.second (hc : corridor a w) (hf : 1 ≤ 32*‖a‖*‖w‖) : isolated a (w-a⁻¹) := by
  intro n hn
  rw [show w-a⁻¹-(n:ℂ)/a = w-((↑(n+1):ℂ)/a) by push_cast; ring]
  by_cases he : n+1 = 0
  · simpa [he] using hf
  exact hc _ he (by omega)

theorem one_distant (ha : a ≠ 0) (w : ℂ) : 1 ≤ 32*‖a‖*‖w-a⁻¹‖ ∨ 1 ≤ 32*‖a‖*‖w‖ := by
  have ht := norm_sub_le w (w-a⁻¹)
  rw [sub_sub_cancel] at ht
  have hn := mul_le_mul_of_nonneg_left ht (norm_nonneg a)
  rw [norm_inv,mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha)] at hn
  by_cases he : 1 ≤ 32*‖a‖*‖w-a⁻¹‖
  · exact Or.inl he
  exact Or.inr (by linarith)

theorem distant_term (hi : Input h a) (hf : 1 ≤ 32*‖a‖*‖z‖) :
    ‖coefficient h a / z‖ ≤ 32*10^12*‖a‖ := by
  have hn : z ≠ 0 := by rintro rfl; norm_num at hf
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
  linarith [coefficient_bound hi]

def pairBound : ℝ := 2*remainderBound

def rate (a w : ℂ) : ℝ := ‖a‖ + (‖w‖⁻¹)^2 + (‖w-a⁻¹‖⁻¹)^2

def drift (b a w : ℂ) : ℂ := b/w + b/(w-a⁻¹)

theorem two_poles (hi : Input h a) (hc : corridor a w)
    (hu : precision*‖a‖ ≤ 1) (hw : precision ≤ ‖w‖) (hw' : precision ≤ ‖w-a⁻¹‖) :
    ‖error (liftMap h a) w - drift (coefficient h a) a w‖ ≤ pairBound*rate a w := by
  unfold drift pairBound rate
  rcases one_distant hi.nonzero w with hs|hs
  · rw [← sub_sub]
    refine (norm_sub_le _ _).trans ((add_le_add (single_pole hi (hc.first hs) hu hw)
      (distant_term hi hs)).trans ?_)
    unfold remainderBound
    linarith [norm_nonneg a,sq_nonneg (‖w‖⁻¹),sq_nonneg (‖w-a⁻¹‖⁻¹)]
  · rw [add_comm (_/w),← sub_sub,← error_period h hi.nonzero w]
    refine (norm_sub_le _ _).trans ((add_le_add (single_pole hi (hc.second hs) hu hw')
      (distant_term hi hs)).trans ?_)
    unfold remainderBound
    linarith [norm_nonneg a,sq_nonneg (‖w‖⁻¹),sq_nonneg (‖w-a⁻¹‖⁻¹)]

end LeanLibrary.LiftDrift
