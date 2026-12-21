module

public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Defs

public section

namespace LeanLibrary.FiniteClusterLimit

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem sample_endpoint {f : ℝ → ℂ} {x : ℂ} (hx : x ∈ endPoints f) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto (f ∘ t) atTop (𝓝 x) := by
  -- BEGIN PROOF
  have hx' : MapClusterPt x (𝓝[>] (0 : ℝ)) f := hx
  obtain ⟨u, hfu, hu⟩ := hx'.exists_seq_tendsto
  have hp : ∀ᶠ n in atTop, 0 < u n := hu.eventually self_mem_nhdsWithin
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  refine ⟨fun n => u (n + N), fun n => hN (n + N) (by omega), ?_, ?_⟩
  · exact (hu.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)
  · exact hfu.comp (tendsto_add_atTop_nat N)
  -- END PROOF

end LeanLibrary.FiniteClusterLimit
