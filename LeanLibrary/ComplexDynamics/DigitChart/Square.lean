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

theorem fraction_square {m y : ℂ} (hm : m ≠ 0) (hy : ‖y‖ ≤ 2 / ‖m‖)
    (hd : ‖y - m⁻¹‖ ≤ 2 / ‖m‖^2) :
    ‖y^2 - (m⁻¹)^2‖ ≤ 6 / ‖m‖^3 := by
  -- BEGIN PROOF
  have hadd : ‖y + m⁻¹‖ ≤ 3 / ‖m‖ := by
    calc
      ‖y + m⁻¹‖ ≤ ‖y‖ + ‖m⁻¹‖ := norm_add_le _ _
      _ ≤ 2 / ‖m‖ + 1 / ‖m‖ := by
        rw [norm_inv, one_div]
        exact add_le_add hy le_rfl
      _ = 3 / ‖m‖ := by rw [← add_div]; norm_num
  have hfactor : y ^ 2 - (m⁻¹) ^ 2 = (y - m⁻¹) * (y + m⁻¹) := by ring
  rw [hfactor, norm_mul]
  calc
    ‖y - m⁻¹‖ * ‖y + m⁻¹‖ ≤ (2 / ‖m‖ ^ 2) * (3 / ‖m‖) :=
      mul_le_mul hd hadd (norm_nonneg _) (by positivity)
    _ = 6 / ‖m‖ ^ 3 := by
      rw [div_mul_div_comm]
      congr 1 <;> ring
  -- END PROOF

end LeanLibrary.DigitChart
