module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem simple_analytic (p : ℕ) (z u : ℕ → ℂ) :
    AnalyticOnNhd ℂ (simpleForm p z u) (poles p z)ᶜ := by
  -- BEGIN PROOF
  intro w hw
  change w ∉ poles p z at hw
  exact Finset.analyticAt_fun_sum (Finset.range p) fun i hi => by
    have hne : w - z i ≠ 0 :=
      sub_ne_zero.mpr fun heq => hw ⟨i, hi, heq.symm⟩
    exact analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const) hne
  -- END PROOF

end LeanLibrary.PrimitiveParameter
