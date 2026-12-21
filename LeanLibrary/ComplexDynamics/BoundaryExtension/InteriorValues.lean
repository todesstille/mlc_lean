module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem branch_inside {p : ℕ} {c z l : ℂ} {F : ℂ → ℂ}
    (hp : 0 < p) (h : Branch p c z l F) :
    ∀ᶠ u in 𝓝 l, u ∈ disk → F u ∈ locus p ∧ mu p (F u) = u := by
  -- BEGIN PROOF
  filter_upwards [h.realizes] with u hu
  intro hud
  obtain ⟨y, hy, hv⟩ := hu hud
  have hatt : Attracts p (F u) y := by
    refine ⟨hp, hy, ?_⟩
    rw [hv]
    simpa only [disk, Metric.mem_ball, dist_zero_right] using hud
  exact ⟨⟨y, hatt⟩, (mu_eq hatt).trans hv⟩
  -- END PROOF

end LeanLibrary.BoundaryExtension
