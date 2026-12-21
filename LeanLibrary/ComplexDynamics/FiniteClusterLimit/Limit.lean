module

public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Defs

public section

namespace LeanLibrary.FiniteClusterLimit

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem converges_of_subsingleton {f : ℝ → ℂ} {K : Set ℂ} (hk : IsCompact K)
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ K) (hu : (endPoints f).Subsingleton) :
    ∃ x ∈ endPoints f, Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  -- BEGIN PROOF
  obtain ⟨x, _, hx⟩ := hk.exists_mapClusterPt_of_frequently hf.frequently
  refine ⟨x, hx, hk.tendsto_nhds_of_unique_mapClusterPt hf ?_⟩
  exact fun y _ hy ↦ hu hy hx
  -- END PROOF

end LeanLibrary.FiniteClusterLimit
