module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem analytic_old {f : Family} {a : ℂ → ℂ} {c : ℂ}
    (hf : AnalyticAt ℂ (uncurry f) (0, c)) (ha : Parent f c a) (q : ℕ) :
    AnalyticAt ℂ (old f a q) 0 := by
  -- BEGIN PROOF
  let graph : ℂ → ℂ × ℂ := fun t => (t, a t)
  have hgraph : AnalyticAt ℂ graph 0 := analyticAt_id.prod ha.analytic
  have hgraph0 : graph 0 = (0, c) := by simp [graph, ha.value]
  have hderiv : AnalyticAt ℂ (fun t => fderiv ℂ (uncurry f) (graph t) (0, 1)) 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp
      (hf.fderiv.comp_of_eq hgraph hgraph0)
  have hnear : ∀ᶠ p in 𝓝 (graph 0), AnalyticAt ℂ (uncurry f) p := by
    rw [hgraph0]
    exact hf.eventually_analyticAt
  have heq : (fun t => fderiv ℂ (uncurry f) (graph t) (0, 1)) =ᶠ[𝓝 0]
      fun t => deriv (f t) (a t) := by
    filter_upwards [hgraph.continuousAt.eventually hnear] with t ht
    exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt (a t)
      ((hasDerivAt_const (a t) t).prodMk (hasDerivAt_id' (a t)))).deriv.symm
  exact (hderiv.congr heq).fun_pow q
  -- END PROOF

end LeanLibrary.Satellite
