module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem form_analytic (p : ℕ) (z u : ℕ → ℂ) :
    AnalyticOnNhd ℂ (form p z u) (poles p z)ᶜ := by
  -- BEGIN PROOF
  intro w hw
  change w ∉ poles p z at hw
  exact Finset.analyticAt_fun_sum (Finset.range p) fun i hi => by
    have hne : w - z i ≠ 0 :=
      sub_ne_zero.mpr fun heq => hw ⟨i, hi, heq.symm⟩
    have hsub : AnalyticAt ℂ (fun ζ : ℂ => ζ - z i) w :=
      analyticAt_id.fun_sub analyticAt_const
    exact (analyticAt_const.fun_div (hsub.fun_pow 2) (pow_ne_zero 2 hne)).fun_add
      (analyticAt_const.fun_div hsub hne)
  -- END PROOF

end LeanLibrary.MultiplierRegularity
