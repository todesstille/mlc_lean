module

public import LeanLibrary.ComplexDynamics.PetalProjection.Defs

public section

namespace LeanLibrary.PetalProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation

theorem project_regular {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V) {a : ℂ} (ha : a ∈ P.region) :
    AnalyticAt ℂ (project P) a ∧ deriv (project P) a ≠ 0 := by
  -- BEGIN PROOF
  have hn := coord_regular P ha
  have hk := neg_ne_zero.mpr kappa_size.2.2
  have hv : criticalValue ≠ 0 := by norm_num [criticalValue]
  have hc : AnalyticAt ℂ P.coord a := P.holomorphic a ha
  have he := ((analyticAt_const (v := -kappa)).fun_mul hc).cexp
  have hd := (hc.differentiableAt.hasDerivAt.const_mul (-kappa)).cexp.const_mul criticalValue
  refine ⟨analyticAt_const.fun_mul he, ?_⟩
  have hd' : deriv (project P) a =
      criticalValue * (Complex.exp (-kappa * P.coord a) * (-kappa * deriv P.coord a)) :=
    hd.deriv
  rw [hd']
  exact mul_ne_zero hv (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hk hn))
  -- END PROOF

end LeanLibrary.PetalProjection
