module

public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Defs

public section

namespace LeanLibrary.SatelliteAttachment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections

theorem attached_intrinsic {p k : ℕ} {a l : ℂ} {S : Set ℂ} {F : ℂ → ℂ}
    (h : Extends p a F) (hl : ‖l‖ = 1) (ha : Attached p k a l S) : Rooted (p*k) (F l) S := by
  -- BEGIN PROOF
  obtain ⟨_, _, G, hG, hroot⟩ := ha
  have hl' : l ∈ closedDisk := by
    simpa only [closedDisk, mem_closedBall, dist_zero_right] using hl.le
  have heq : F l = G l := (extension_unique h hG hl').eq_of_nhds
  rw [heq]
  exact hroot
  -- END PROOF

end LeanLibrary.SatelliteAttachment
