module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem order_two_jets {f : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ f a)
    (ho : analyticOrderAt f a = 2) :
    deriv f a = 0 ∧ deriv (deriv f) a ≠ 0 := by
  -- BEGIN PROOF
  obtain ⟨hlow, htop⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha (n := 2)).mp ho
  refine ⟨?_, ?_⟩
  · simpa only [iteratedDeriv_one] using hlow 1 (by decide)
  · simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using htop
  -- END PROOF

end LeanLibrary.PrimitiveParameter
