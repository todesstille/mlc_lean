module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem equal_period_of_nearby_return {p d : ℕ} {c z : ℂ} (hd : 0 < d) (hle : d ≤ p)
    (hc : (c,z) ∈ closure (marked p disk))
    (he : ∀ᶠ w in 𝓝 ((c,z) : ℂ × ℂ), (quadraticMap w.1)^[p] w.2 = w.2 →
      (quadraticMap w.1)^[d] w.2 = w.2) :
    d = p := by
  -- BEGIN PROOF
  obtain ⟨w, hret, hw⟩ := mem_closure_iff_nhds.mp hc _ he
  have hper : minimalPeriod (quadraticMap w.1) w.2 = p := hw.1
  have hfix : (quadraticMap w.1)^[p] w.2 = w.2 := by
    rw [← hper]
    exact iterate_minimalPeriod
  have hpt : IsPeriodicPt (quadraticMap w.1) d w.2 := hret hfix
  exact hle.antisymm (hper ▸ hpt.minimalPeriod_le hd)
  -- END PROOF

end LeanLibrary.HyperbolicComponents
