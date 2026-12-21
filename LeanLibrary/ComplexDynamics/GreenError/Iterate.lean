module

public import LeanLibrary.ComplexDynamics.GreenError.Defs

public section

namespace LeanLibrary.GreenError

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight

theorem log_upper_iterate {c : ℂ}
    (h : ∀ z, logSize (quadraticMap c z) + logCost c ≤ 2*(logSize z + logCost c))
    (z : ℂ) (n : ℕ) : logSize ((quadraticMap c)^[n] z) + logCost c ≤
      (2:ℝ)^n * (logSize z + logCost c) := by
  -- BEGIN PROOF
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc
      _ ≤ 2 * (logSize ((quadraticMap c)^[n] z) + logCost c) := h _
      _ ≤ 2 * ((2 : ℝ)^n * (logSize z + logCost c)) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by ring
  -- END PROOF

end LeanLibrary.GreenError
