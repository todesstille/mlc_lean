module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem center_product {c : ℂ} {p : ℕ} {x : ℂ → ℂ} (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) 0 = p)
    (hx : Satellite.Parent (family c p) 0 x) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 ≠ 0 ∧
      multiplier c p x = fun t => x t * H t := by
  -- BEGIN PROOF
  let F (i : ℕ) (t : ℂ) := 2 * family c i t (x t)
  let H (t : ℂ) := 2 * ∏ i ∈ Finset.Ico 1 p, F i t
  have hgraph : AnalyticAt ℂ (fun t : ℂ => (t, x t)) 0 := analyticAt_id.prod hx.analytic
  have hF (i : ℕ) : AnalyticAt ℂ (F i) 0 := by
    have h : AnalyticAt ℂ (fun t => family c i t (x t)) 0 := by
      change AnalyticAt ℂ (uncurry (family c i) ∘ fun t => (t, x t)) 0
      exact (analytic_family c i (0, x 0)).comp_of_eq hgraph rfl
    exact analyticAt_const.fun_mul h
  refine ⟨H, analyticAt_const.fun_mul ((Finset.Ico 1 p).analyticAt_fun_prod (fun i _ => hF i)),
    ?_, ?_⟩
  · apply mul_ne_zero two_ne_zero
    refine Finset.prod_ne_zero_iff.mpr fun i hi => mul_ne_zero two_ne_zero ?_
    obtain ⟨hi₀, hip⟩ := Finset.mem_Ico.mp hi
    intro hret
    change family c i 0 (x 0) = 0 at hret
    rw [family, add_zero, hx.value] at hret
    have hperiod : IsPeriodicPt (quadraticMap c) i 0 := hret
    have hle := hperiod.minimalPeriod_le hi₀
    exact hip.not_ge (hper ▸ hle)
  · funext t
    change deriv ((quadraticMap (c + t))^[p]) (x t) = x t * H t
    rw [Dynamics.deriv_iterate_eq_prod (fun _ _ => differentiableAt_quadraticMap _ _)]
    simp only [deriv_quadraticMap]
    change (∏ i ∈ Finset.range p, F i t) = x t * H t
    rw [Finset.prod_range_eq_mul_Ico _ hp]
    simp only [F, H, family, Function.iterate_zero_apply]
    ring
  -- END PROOF

end LeanLibrary.PrimitiveParameter
