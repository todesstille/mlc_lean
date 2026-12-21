module

public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Defs

public section

namespace LeanLibrary.FiniteClusterLimit

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem arc_outside {f : ℝ → ℂ} {x y : ℂ} {r : ℝ} (hy : y ∈ endPoints f) (hr : r < dist y x) :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), r < dist (f t) x := by
  -- BEGIN PROOF
  have hc : Continuous (fun z : ℂ ↦ dist z x) := continuous_id.dist continuous_const
  have he : ∀ᶠ z : ℂ in 𝓝 y, r < dist z x :=
    continuousAt_const.eventually_lt hc.continuousAt hr
  exact MapClusterPt.frequently hy he
  -- END PROOF

end LeanLibrary.FiniteClusterLimit
