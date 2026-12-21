module

public import LeanLibrary.ComplexDynamics.DigitChart.Defs

public section

namespace LeanLibrary.DigitChart

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation
open LeanLibrary.RotationInverse

theorem sector_margin {r : ℝ} {m u : ℂ} (hm : Large r m) (hu : ‖u + m⁻¹‖ ≤ errDigit r / ‖m‖^2) :
    ‖m * u + 1‖ < 1/4 := by
  -- BEGIN PROOF
  have hn : 0 < ‖m‖ := by linarith [hm.big]
  have hm₀ : m ≠ 0 := norm_pos_iff.mp hn
  have hfactor : m * (u + m⁻¹) = m * u + 1 := by
    rw [mul_add, mul_inv_cancel₀ hm₀]
  rw [← hfactor, norm_mul]
  calc
    ‖m‖ * ‖u + m⁻¹‖ ≤ ‖m‖ * (errDigit r / ‖m‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hu hn.le
    _ = errDigit r / ‖m‖ := by field_simp [hn.ne']
    _ < 1 / 4 := (div_lt_iff₀ hn).2 (by linarith [hm.margin])
  -- END PROOF

end LeanLibrary.DigitChart
