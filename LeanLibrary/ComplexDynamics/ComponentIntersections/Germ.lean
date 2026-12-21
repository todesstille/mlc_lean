module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Defs

public section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

theorem equal_components {p : ℕ} {a b l : ℂ} {F G : ℂ → ℂ}
    (h : Extends p a F) (k : Extends p b G) (hl : ‖l‖ = 1)
    (he : ∀ᶠ u in 𝓝 l, u ∈ disk → F u = G u) : region p a = region p b := by
  -- BEGIN PROOF
  have hcl : l ∈ closure disk := by
    simpa only [disk, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, hl]
      using (show (1 : ℝ) ≤ 1 from le_rfl)
  obtain ⟨u, hu, hud⟩ := mem_closure_iff_nhds.mp hcl _ he
  have hFa : F u ∈ region p a := h.inside.backward hud
  have hFb : F u ∈ region p b := (hu hud).symm ▸ k.inside.backward hud
  exact (connectedComponentIn_eq hFa).trans (connectedComponentIn_eq hFb).symm
  -- END PROOF

end LeanLibrary.ComponentIntersections
