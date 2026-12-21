module

public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Defs

public section

namespace LeanLibrary.SatelliteAttachment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections

theorem attached_touch {p k : ℕ} {a b l : ℂ} {F G : ℂ → ℂ}
    (h : Extends p a F) (g : Extends (p*k) b G) (hl : ‖l‖ = 1) (he : G 1 = F l) :
    Touch p (p*k) a b (F l) := by
  -- BEGIN PROOF
  have hlmem : l ∈ closedDisk := by simp [closedDisk, mem_closedBall, hl]
  have h₁ : (1 : ℂ) ∈ closedDisk := by simp [closedDisk, mem_closedBall]
  exact ⟨h.image ▸ Set.mem_image_of_mem F hlmem, g.image ▸ ⟨1, h₁, he⟩⟩
  -- END PROOF

end LeanLibrary.SatelliteAttachment
