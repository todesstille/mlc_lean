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

theorem fraction_error {m v : ℂ} (hm : m ≠ 0) (hn : m-v ≠ 0) (hv : ‖v‖ ≤ 1)
    (hy : ‖fraction m v‖ ≤ 2 / ‖m‖) :
    ‖fraction m v - m⁻¹‖ ≤ 2 / ‖m‖^2 := by
  -- BEGIN PROOF
  have he : fraction m v - m⁻¹ = v * fraction m v * m⁻¹ := by
    unfold fraction
    field_simp [hm, hn]
    ring
  rw [he, norm_mul, norm_mul, norm_inv]
  calc
    ‖v‖ * ‖fraction m v‖ * ‖m‖⁻¹ ≤ 1 * (2 / ‖m‖) * ‖m‖⁻¹ := by gcongr
    _ = 2 / ‖m‖^2 := by rw [one_mul, ← div_eq_mul_inv, div_div, pow_two]
  -- END PROOF

end LeanLibrary.DigitChart
