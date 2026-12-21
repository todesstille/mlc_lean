module

public import LeanLibrary.ComplexDynamics.ExternalPotential.Defs

public section

namespace LeanLibrary.ExternalPotential

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate

theorem log_square_iter (z : ℂ) (n : ℕ) :
    ((2 : ℝ)⁻¹)^n * Real.log ‖squareIter n z‖ = Real.log ‖z‖ := by
  -- BEGIN PROOF
  rw [squareIter, norm_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, inv_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)), one_mul]
  -- END PROOF

end LeanLibrary.ExternalPotential
