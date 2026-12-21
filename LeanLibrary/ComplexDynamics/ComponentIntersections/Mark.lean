module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Defs

public section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

theorem equal_from_mark {p : ℕ} {a b c z l : ℂ} {F G : ℂ → ℂ}
    (hp : 0 < p) (h : Extends p a F) (k : Extends p b G)
    (hl : ‖l‖ = 1) (hx : Landing p a c z l) (hy : Landing p b c z l) :
    ∀ᶠ u in 𝓝 l, u ∈ disk → F u = G u := by
  -- BEGIN PROOF
  obtain ⟨A, hA, _⟩ := landing_branch hp hl hx
  filter_upwards [branch_agrees hp h.inside hx hA, branch_agrees hp k.inside hy hA]
    with u hF hG hu
  exact (hF hu).symm.trans (hG hu)
  -- END PROOF

end LeanLibrary.ComponentIntersections
