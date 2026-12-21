module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem agree_at_circle {l : ℂ} {F G : ℂ → ℂ} (hl : ‖l‖ = 1)
    (hf : AnalyticAt ℂ F l) (hg : AnalyticAt ℂ G l)
    (he : ∀ᶠ u in 𝓝 l, u ∈ disk → F u = G u) : F =ᶠ[𝓝 l] G := by
  -- BEGIN PROOF
  have hl' : l ∈ closure disk := by
    rw [disk, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, hl]
  have hnot : l ∉ disk := by
    simpa only [disk, mem_ball, dist_zero_right, hl] using (lt_irrefl (1 : ℝ))
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  by_contra hdeny
  have hneq : ∀ᶠ u in 𝓝[≠] l, F u ≠ G u := not_not.mp hdeny
  have hsep := eventually_nhdsWithin_iff.mp hneq
  have hnear : ∀ᶠ u in 𝓝 l, (u ∈ disk → F u = G u) ∧ (u ≠ l → F u ≠ G u) :=
    he.and hsep
  obtain ⟨u, huc, hud⟩ := mem_closure_iff_nhds.mp hl' _ hnear
  have hne : u ≠ l := fun heq => hnot (heq ▸ hud)
  exact huc.2 hne (huc.1 hud)
  -- END PROOF

end LeanLibrary.BoundaryExtension
