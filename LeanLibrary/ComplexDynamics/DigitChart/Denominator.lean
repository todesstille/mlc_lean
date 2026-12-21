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

theorem large_gap {m v : ℂ} (hm : 2 < ‖m‖) (hv : ‖v‖ ≤ 1) :
    m ≠ 0 ∧ m-v ≠ 0 ∧ ‖fraction m v‖ ≤ 2 / ‖m‖ := by
  -- BEGIN PROOF
  have hmpos : 0 < ‖m‖ := by linarith
  have hgap : ‖m‖ / 2 ≤ ‖m - v‖ := by
    have h := norm_sub_norm_le m v
    linarith
  refine ⟨norm_pos_iff.mp hmpos, norm_pos_iff.mp (by linarith), ?_⟩
  rw [fraction, norm_inv, ← one_div]
  calc
    1 / ‖m - v‖ ≤ 1 / (‖m‖ / 2) := one_div_le_one_div_of_le (by positivity) hgap
    _ = 2 / ‖m‖ := by rw [div_div_eq_mul_div, one_mul]
  -- END PROOF

end LeanLibrary.DigitChart
