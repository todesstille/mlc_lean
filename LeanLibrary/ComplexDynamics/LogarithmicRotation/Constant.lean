module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Defs

public section

namespace LeanLibrary.LogarithmicRotation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint

theorem kappa_size : 3 < ‖kappa‖ ∧ ‖kappa‖ < 9 ∧ kappa ≠ 0 := by
  -- BEGIN PROOF
  have hn : ‖kappa‖ = 2 * Real.pi := by
    rw [kappa, norm_mul, norm_mul, Complex.norm_I, mul_one]
    norm_num [Complex.norm_real, abs_of_nonneg Real.pi_pos.le]
  have hlo : 3 < ‖kappa‖ := by rw [hn]; linarith [Real.two_le_pi]
  have hup : ‖kappa‖ < 9 := by rw [hn]; linarith [Real.pi_le_four]
  exact ⟨hlo, hup, norm_pos_iff.mp (by linarith)⟩
  -- END PROOF

end LeanLibrary.LogarithmicRotation
