module

public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Defs

public section

namespace LeanLibrary.FiniteClusterLimit

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem sphere_endpoint {f : ℝ → ℂ} {x : ℂ} {r : ℝ}
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ sphere x r) :
    r ∈ (fun z => dist z x) '' endPoints f := by
  -- BEGIN PROOF
  obtain ⟨z, hz, hc⟩ := (isCompact_sphere x r).exists_mapClusterPt_of_frequently h
  exact ⟨z, hc, mem_sphere.mp hz⟩
  -- END PROOF

end LeanLibrary.FiniteClusterLimit
