module

public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Defs

public section

namespace LeanLibrary.ParabolicInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem error_numerator {A z v : ℂ} (hu : ‖A‖ ≤ 7/2) (hv : ‖v-1‖ ≤ 4*‖z‖)
    (ht : ‖v-1-A*z‖ ≤ 200000 * ‖z‖^2) :
    ‖v-1-A*z*v‖ ≤ 250000 * ‖z‖^2 := by
  -- BEGIN PROOF
  have hp : ‖A * z * (v - 1)‖ ≤ 14 * ‖z‖^2 := by
    rw [norm_mul, norm_mul]
    calc
      ‖A‖ * ‖z‖ * ‖v - 1‖ ≤ (7 / 2 * ‖z‖) * (4 * ‖z‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hu (norm_nonneg z)) hv (norm_nonneg _)
          (by positivity)
      _ = 14 * ‖z‖^2 := by ring
  rw [show v - 1 - A * z * v = (v - 1 - A * z) - A * z * (v - 1) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add ht hp).trans (by nlinarith [sq_nonneg ‖z‖]))
  -- END PROOF

end LeanLibrary.ParabolicInfinity
