module

public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Defs

public section

namespace LeanLibrary.FiniteClusterLimit

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem arc_crosses {f : ℝ → ℂ} {x : ℂ} {r : ℝ} (hc : ContinuousOn f (Ioi 0))
    (ha : ∃ᶠ t in 𝓝[>] (0 : ℝ), dist (f t) x < r)
    (hb : ∃ᶠ t in 𝓝[>] (0 : ℝ), r < dist (f t) x) :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ sphere x r := by
  -- BEGIN PROOF
  let basis := nhdsGT_basis (0 : ℝ)
  refine basis.frequently_iff.mpr fun ε hε => ?_
  obtain ⟨a, ha_mem, ha_lt⟩ := basis.frequently_iff.mp ha ε hε
  obtain ⟨b, hb_mem, hb_gt⟩ := basis.frequently_iff.mp hb ε hε
  have hd : ContinuousOn (fun t => dist (f t) x) (Ioo 0 ε) :=
    (continuous_id.dist (continuous_const : Continuous (fun _ : ℂ => x))).comp_continuousOn
      (hc.mono Ioo_subset_Ioi_self)
  obtain ⟨t, ht, heq⟩ := isPreconnected_Ioo.intermediate_value ha_mem hb_mem hd
    (show r ∈ Icc (dist (f a) x) (dist (f b) x) from ⟨ha_lt.le, hb_gt.le⟩)
  exact ⟨t, ht, mem_sphere.mpr heq⟩
  -- END PROOF

end LeanLibrary.FiniteClusterLimit
