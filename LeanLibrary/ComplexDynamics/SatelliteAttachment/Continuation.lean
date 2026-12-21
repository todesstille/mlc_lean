module

public import LeanLibrary.ComplexDynamics.SatelliteAttachment.Defs

public section

namespace LeanLibrary.SatelliteAttachment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections

theorem continue_slice {p : ℕ} {a l : ℂ} {F G : ℂ → ℂ} {r : ℝ} (hl : ‖l‖ = 1)
    (hf : AnalyticAt ℂ F l) (hg : Extends p a G) (hr : 0 < r)
    (hm : MapsTo F (ball l r ∩ disk) (region p a))
    (he : ∀ u ∈ ball l r ∩ disk, mu p (F u) = u) :
    F =ᶠ[𝓝 l] G := by
  -- BEGIN PROOF
  have hmem : l ∈ closedDisk := mem_closedBall_zero_iff.mpr hl.le
  exact agree_at_circle hl hf (hg.analytic l hmem) (slice_agrees hg.inside hr hm he)
  -- END PROOF

end LeanLibrary.SatelliteAttachment
