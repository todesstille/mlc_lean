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

theorem chart_slope {r : ℝ} {b g : ℂ → ℂ} (h : Branch b g r) {m v : ℂ} (hm : m ≠ 0)
    (ha : fraction m v ∈ ball (0 : ℂ) (targetR r)) (hy : ‖fraction m v‖ ≤ 2 / ‖m‖)
    (hs : ‖(fraction m v)^2 - (m⁻¹)^2‖ ≤ 6 / ‖m‖^3)
    (he : deriv (digit g m) v = deriv g (fraction m v) * (fraction m v)^2) :
    ‖deriv (digit g m) v + (m⁻¹)^2‖ ≤ errDigit r / ‖m‖^3 := by
  -- BEGIN PROOF
  let y := fraction m v
  have hl : 0 ≤ lossR r := by unfold lossR; positivity [h.pos]
  have hid : deriv (digit g m) v + (m⁻¹)^2 =
      (deriv g y + 1) * y^2 - (y^2 - (m⁻¹)^2) := by
    rw [he]
    change deriv g y * y^2 + (m⁻¹)^2 = _
    ring
  have hb : ‖(deriv g y + 1) * y^2‖ ≤ lossR r * ‖y‖^3 := by
    rw [norm_mul, norm_pow]
    calc
      _ ≤ (lossR r * ‖y‖) * ‖y‖^2 :=
        mul_le_mul_of_nonneg_right (h.slope y ha) (sq_nonneg _)
      _ = lossR r * ‖y‖^3 := by ring
  rw [hid]
  calc
    _ ≤ ‖(deriv g y + 1) * y^2‖ + ‖y^2 - (m⁻¹)^2‖ := norm_sub_le _ _
    _ ≤ lossR r * ‖y‖^3 + 6 / ‖m‖^3 := add_le_add hb hs
    _ ≤ lossR r * (2 / ‖m‖)^3 + 6 / ‖m‖^3 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy 3) hl) le_rfl
    _ = errDigit r / ‖m‖^3 := by rw [div_pow, errDigit]; ring
  -- END PROOF

end LeanLibrary.DigitChart
