module

public import LeanLibrary.ComplexDynamics.SatelliteTangency.Defs

public section

namespace LeanLibrary.SatelliteTangency

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem parent_unfolds {p : ℕ} {c z : ℂ} {x : ℂ → ℂ}
    (hp : 0 < p) (he : minimalPeriod (quadraticMap c) z = p)
    (hx : Satellite.Parent (family c p) z x) :
    Unfolds p c z (multiplier c p x) := by
  -- BEGIN PROOF
  intro V hV
  have htend : Tendsto x (𝓝 0) (𝓝 z) := by
    simpa only [hx.value] using hx.analytic.continuousAt.tendsto
  have hpair : Tendsto (fun t ↦ (t, x t)) (𝓝 0) (𝓝 (0,z)) :=
    tendsto_id.prodMk_nhds htend
  have hevent : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ y ∈ V,
      minimalPeriod (quadraticMap (c+t)) y = p ∧ value p (c+t,y) = multiplier c p x t := by
    filter_upwards [htend.eventually hV, hpair.eventually (exact_period_near hp he), hx.fixed]
      with t ht hper hfix
    exact ⟨x t, ht, hper hfix, rfl⟩
  exact hevent.filter_mono nhdsWithin_le_nhds
  -- END PROOF

end LeanLibrary.SatelliteTangency
