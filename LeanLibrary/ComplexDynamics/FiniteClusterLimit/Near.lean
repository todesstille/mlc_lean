module

public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Defs

public section

namespace LeanLibrary.FiniteClusterLimit

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem arc_inside {f : ℝ → ℂ} {x : ℂ} {r : ℝ} (hx : x ∈ endPoints f) (hr : 0 < r) :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), dist (f t) x < r := by
  -- BEGIN PROOF
  change MapClusterPt x (𝓝[>] (0 : ℝ)) f at hx
  exact hx.frequently (ball_mem_nhds x hr)
  -- END PROOF

end LeanLibrary.FiniteClusterLimit
