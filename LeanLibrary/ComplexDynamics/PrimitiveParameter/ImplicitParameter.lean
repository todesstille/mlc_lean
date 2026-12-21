module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem solve_parameter {c a : ℂ} {p : ℕ}
    (ha : family c p 0 a = a) (hr : response c p a ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧ f a = 0 ∧
      (∀ᶠ z in 𝓝 a, family c p (f z) z = z) ∧
      ∀ᶠ w in 𝓝 ((0,a) : ℂ × ℂ), family c p w.1 w.2 = w.2 ↔ f w.2 = w.1 := by
  -- BEGIN PROOF
  let H : ℂ × ℂ → ℂ := fun w ↦ family c p w.2 w.1 - w.1
  have hswap : AnalyticAt ℂ (Prod.swap : ℂ × ℂ → ℂ × ℂ) (a, 0) :=
    analyticAt_snd.prod analyticAt_fst
  have hH : AnalyticAt ℂ H (a, 0) :=
    ((analytic_family c p (0, a)).comp_of_eq hswap rfl).fun_sub analyticAt_fst
  have hzero : H (a, 0) = 0 := sub_eq_zero.mpr ha
  have hpartial : deriv (fun t ↦ H (a, t)) 0 ≠ 0 := by
    change deriv (fun t ↦ family c p t a - a) 0 ≠ 0
    rw [deriv_sub_const]
    exact hr
  obtain ⟨f, hf, hf₀, hgraph, hunique⟩ :=
    hH.exists_analyticAt_eventually_eq_zero_iff hzero hpartial
  refine ⟨f, hf, hf₀, hgraph.mono (fun z hz ↦ sub_eq_zero.mp hz), ?_⟩
  have htend : Tendsto (Prod.swap : ℂ × ℂ → ℂ × ℂ) (𝓝 (0, a)) (𝓝 (a, 0)) :=
    continuous_swap.continuousAt
  exact (htend.eventually hunique).mono (fun w hw ↦ sub_eq_zero.symm.trans hw)
  -- END PROOF

end LeanLibrary.PrimitiveParameter
