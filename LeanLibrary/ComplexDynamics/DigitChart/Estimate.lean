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

theorem chart_error {r : ℝ} {b g : ℂ → ℂ} (h : Branch b g r) {m v : ℂ} (hm : m ≠ 0)
    (ha : fraction m v ∈ ball (0 : ℂ) (targetR r)) (hy : ‖fraction m v‖ ≤ 2 / ‖m‖)
    (hd : ‖fraction m v - m⁻¹‖ ≤ 2 / ‖m‖^2) :
    ‖digit g m v + m⁻¹‖ ≤ errDigit r / ‖m‖^2 := by
  -- BEGIN PROOF
  have hl : 0 ≤ lossR r := by unfold lossR; positivity [h.pos]
  have he : digit g m v + m⁻¹ = (g (fraction m v) + fraction m v) - (fraction m v - m⁻¹) := by
    unfold digit
    ring
  rw [he]
  calc
    _ ≤ ‖g (fraction m v) + fraction m v‖ + ‖fraction m v - m⁻¹‖ := norm_sub_le _ _
    _ ≤ lossR r * ‖fraction m v‖^2 + 2 / ‖m‖^2 := add_le_add (h.value _ ha) hd
    _ ≤ lossR r * (2 / ‖m‖)^2 + 2 / ‖m‖^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hl) le_rfl
    _ = (4 * lossR r + 2) / ‖m‖^2 := by rw [div_pow]; ring
    _ ≤ errDigit r / ‖m‖^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      unfold errDigit
      linarith
  -- END PROOF

end LeanLibrary.DigitChart
