module

public import LeanLibrary.ComplexDynamics.ExternalInfinity.Defs

public section

namespace LeanLibrary.ExternalInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries

theorem inverse_regular {g : ℂ → ℂ} (ha : AnalyticAt ℂ g 0) (hn : g 0 = 1) :
    AnalyticAt ℂ (inverseValue g) 0 ∧ deriv (inverseValue g) 0 = 1 := by
  -- BEGIN PROOF
  have hne : g 0 ≠ 0 := by rw [hn]; exact one_ne_zero
  have hd := (hasDerivAt_id' (0 : ℂ)).fun_div ha.differentiableAt.hasDerivAt hne
  refine ⟨analyticAt_id.fun_div ha hne, ?_⟩
  have he : deriv (inverseValue g) 0 = (1 * g 0 - 0 * deriv g 0) / g 0 ^ 2 := hd.deriv
  simp only [he, hn, one_mul, zero_mul, sub_zero, one_pow, div_one]
  -- END PROOF

end LeanLibrary.ExternalInfinity
