module

public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Defs

public section

namespace LeanLibrary.SatelliteAttachment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections

theorem lens_point {l : ℂ} {r : ℝ} (hl : ‖l‖ = 1) (hr : 0 < r) :
    (ball l r ∩ disk).Nonempty := by
  -- BEGIN PROOF
  have hl' : l ∈ closure disk := by
    rw [disk, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, hl]
  exact mem_closure_iff_nhds.mp hl' _ (ball_mem_nhds l hr)
  -- END PROOF

end LeanLibrary.SatelliteAttachment
