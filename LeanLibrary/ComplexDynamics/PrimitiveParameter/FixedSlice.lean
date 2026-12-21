module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem slice_slope {c a : ℂ} {p : ℕ}
    (hn : deriv (deriv (fun z => z - family c p 0 z)) a ≠ 0) :
    deriv (fun z => movingMultiplier c p (0,z)) a ≠ 0 := by
  -- BEGIN PROOF
  have hG (z : ℂ) : AnalyticAt ℂ (family c p 0) z :=
    (analytic_family c p (0, z)).curry_right
  have heq : deriv (fun z => z - family c p 0 z) = fun z => 1 - deriv (family c p 0) z := by
    funext z
    exact ((hasDerivAt_id' z).fun_sub (hG z).differentiableAt.hasDerivAt).deriv
  rw [heq, ((hG a).deriv.differentiableAt.hasDerivAt.const_sub (1 : ℂ)).deriv] at hn
  exact neg_ne_zero.mp hn
  -- END PROOF

end LeanLibrary.PrimitiveParameter
