module

public import LeanLibrary.ComplexDynamics.OppositeLanding.Result

/-! The free-disk representation throughout the terminal portion of the standard axis. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetRayFormula

open Complex Function Set Filter Metric Topology
open scoped ComplexConjugate
open LeanLibrary.DynamicalRays LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants
open LeanLibrary.CanonicalRays LeanLibrary.CanonicalFixedMarks
open LeanLibrary.QuadrantMotion LeanLibrary.QuadrantDisks
open LeanLibrary.BackwardProgress LeanLibrary.ZeroRayTurns LeanLibrary.FirstPhaseGeometry
open LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk LeanLibrary.FirstPhaseDisks
variable {α : ℚ} {a c w u z β : ℂ} {P Q L X σ : ℝ} {G : ℂ → ℂ}

open LeanLibrary.OppositeLanding

open LeanLibrary.RegularPullbacks LeanLibrary.StabilizedBranches LeanLibrary.ExteriorSheets
open LeanLibrary.SheetEnds LeanLibrary.KoenigsGerms LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorPolygon
variable {p : ℕ} {M b : ℂ} {κ V B : ℂ → ℂ} {i : Family c p M V (seriesAt c)}

open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.SquaringPolygon
variable {s t : ℝ}

/-- The article uses y=2^(-X)/16. The quadrant estimates start
at field height 16, so that the two clocks differ by a fixed offset. -/
def level (X : ℝ) := Real.exp (-(X*Real.log 2))/16
def offset := Real.log (128/Real.pi)/Real.log 2
def clock (s : ℝ) := -Real.log (16*s)/Real.log 2
def axisPt (X : ℝ) := (level X:ℂ)+I/2
def value (c : ℂ) (X : ℝ) := point (seriesAt c) (level X)

theorem log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem offset_pos : 0 < offset :=
  div_pos (Real.log_pos ((one_lt_div Real.pi_pos).mpr (by linarith [Real.pi_lt_four]))) log_pos
theorem level_pos (X : ℝ) : 0 < level X := by unfold level; positivity
theorem level_power (X : ℝ) : level X = (2:ℝ)^(-X)/16 := by
  rw [level,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_neg,mul_comm (Real.log 2)]

theorem in_cell (hx : 0 ≤ X) : axisPt X ∈ polygon := by
  apply SquaringPolygon.axis (level_pos X)
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx log_pos.le))
  unfold SquaringPolygon.height level
  linarith

theorem level_clock (hs : 0 < s) : level (clock s) = s := by
  rw [level,clock,div_mul_cancel₀ _ log_pos.ne',neg_neg,Real.exp_log (by positivity)]
  ring

theorem clock_le (hs : 0 < s) (hs' : s ≤ level X) : X ≤ clock s := by
  rw [clock,le_div_iff₀ log_pos]
  have hi := Real.log_le_log (by positivity : 0 < 16*s)
    (show 16*s ≤ Real.exp (-(X*Real.log 2)) by unfold level at hs';linarith)
  rw [Real.log_exp] at hi
  linarith

theorem clocks (X : ℝ) : scale (X+offset) = 2*Real.pi*level X := by
  rw [scale,offset,add_mul,div_mul_cancel₀ _ log_pos.ne',neg_add,Real.exp_add,
    Real.exp_neg (Real.log _),Real.exp_log (by positivity),level]
  field_simp
  ring

theorem synchronized (c : ℂ) (X : ℝ) :
    value c X = ray (seriesAt c) (X+offset) := by
  rw [value,point_ray,ofReal_im,ofReal_re,ray,clocks]
  simp [direction]

theorem critical_value (hc : c ∈ mandelbrotSet) : c ∈ filled c := by
  simpa [quadraticMap] using (filled_iter_iff c 0 1).mpr (critical_filled hc)

end LeanLibrary.SheetRayFormula
