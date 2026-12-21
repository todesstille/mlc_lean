module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem satellite_realizes {p : ℕ} {c : ℂ} {μ g : ℂ → ℂ}
    (hr : ∀ᶠ u in 𝓝 (1 : ℂ), μ (g u) = u)
    (ht : Tendsto g (𝓝[≠] 1) (𝓝[≠] 0))
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ z, minimalPeriod (quadraticMap (c+t)) z = p ∧
      deriv ((quadraticMap (c+t))^[p]) z = μ t) :
    ∀ᶠ u in 𝓝 (1 : ℂ), u ∈ disk → ∃ z, minimalPeriod (quadraticMap (c + g u)) z = p ∧
      value p (c + g u,z) = u := by
  -- BEGIN PROOF
  have hcycle := eventually_nhdsWithin_iff.mp (ht.eventually he)
  filter_upwards [hr, hcycle] with u hu hcycle'
  intro hud
  have hne : u ≠ 1 := by
    intro h
    subst u
    simpa [disk, Metric.mem_ball] using hud
  obtain ⟨z, hz, hm⟩ := hcycle' hne
  exact ⟨z, hz, hm.trans hu⟩
  -- END PROOF

end LeanLibrary.BoundaryExtension
