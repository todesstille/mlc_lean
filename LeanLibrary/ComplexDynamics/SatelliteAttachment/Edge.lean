module

public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Defs

public section

namespace LeanLibrary.SatelliteAttachment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections

theorem boundary_image {p : ℕ} {a l : ℂ} {F : ℂ → ℂ} (h : Extends p a F) (hl : ‖l‖ = 1) :
    F l ∈ frontier (region p a) := by
  -- BEGIN PROOF
  rw [← h.circle]
  exact mem_image_of_mem F (by simpa only [mem_sphere, dist_zero_right] using hl)
  -- END PROOF

end LeanLibrary.SatelliteAttachment
