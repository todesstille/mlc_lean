module

public import LeanLibrary.ComplexDynamics.ScaledIteration.Defs

public section

namespace LeanLibrary.ScaledIteration

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit

theorem step_bound (c : ℂ) {z : ℂ} (hz : z ∈ unitBall) (n : ℕ) :
    ‖highIter c n z‖ ≤ ‖z‖^((2 : ℕ)^n) := by
  -- BEGIN PROOF
  unfold highIter
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', step_norm, pow_succ (2 : ℕ) n, pow_mul]
    exact (mul_le_of_le_one_left (sq_nonneg _) (basin_range c).2).trans
      (pow_le_pow_left₀ (norm_nonneg _) ih 2)
  -- END PROOF

end LeanLibrary.ScaledIteration
