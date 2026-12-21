module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem inverse_at_one {μ g : ℂ → ℂ} (h : Coordinate μ 0 g) (ho : μ 0 = 1) :
    AnalyticAt ℂ g 1 ∧ g 1 = 0 ∧ deriv g 1 ≠ 0 ∧
      (∀ᶠ u in 𝓝 (1 : ℂ), μ (g u) = u) ∧ Tendsto g (𝓝[≠] 1) (𝓝[≠] 0) := by
  -- BEGIN PROOF
  have hg : AnalyticAt ℂ g 1 := by simpa only [ho] using h.inverse
  have hg1 : g 1 = 0 := by simpa only [ho] using h.left.self_of_nhds
  have hright : ∀ᶠ u in 𝓝 (1 : ℂ), μ (g u) = u := by
    simpa only [ho] using h.right
  have hne : deriv g 1 ≠ 0 := by
    have heq : μ ∘ g =ᶠ[𝓝 (1 : ℂ)] id := hright
    have hd : deriv (μ ∘ g) 1 = 1 := heq.deriv_eq.trans (deriv_id 1)
    have hμ : DifferentiableAt ℂ μ (g 1) := hg1.symm ▸ h.analytic.differentiableAt
    intro hg'
    rw [deriv_comp 1 hμ hg.differentiableAt, hg', mul_zero] at hd
    exact zero_ne_one hd
  refine ⟨hg, hg1, hne, hright, tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩⟩
  · rw [← hg1]
    exact hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · have hpunctured : ∀ᶠ u in 𝓝[≠] (1 : ℂ), u ≠ 1 := self_mem_nhdsWithin
    filter_upwards [hpunctured, hright.filter_mono nhdsWithin_le_nhds] with u hu heq
    intro hz
    change g u = 0 at hz
    exact hu (heq.symm.trans (by rw [hz, ho]))
  -- END PROOF

end LeanLibrary.BoundaryExtension
