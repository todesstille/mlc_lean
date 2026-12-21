module

public import LeanLibrary.ComplexDynamics.SecondMultiplier.Defs

public section

namespace LeanLibrary.SecondMultiplier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting

theorem error_size {l x u : ℂ} (hl : ‖l‖ ≤ 2) (hx : ‖x‖ ≤ 3 * ‖l-1‖)
    (hu : ‖u‖ ≤ 400000 * ‖x‖^2) :
    ‖l * u‖ ≤ errorConstant * ‖l-1‖^2 := by
  -- BEGIN PROOF
  rw [norm_mul]
  calc
    ‖l‖ * ‖u‖ ≤ 2 * (400000 * ‖x‖ ^ 2) := mul_le_mul hl hu (norm_nonneg u) (by norm_num)
    _ ≤ 2 * (400000 * (3 * ‖l - 1‖) ^ 2) := by gcongr
    _ = 7200000 * ‖l - 1‖ ^ 2 := by ring
    _ ≤ errorConstant * ‖l - 1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num [errorConstant]) (sq_nonneg _)
  -- END PROOF

end LeanLibrary.SecondMultiplier
