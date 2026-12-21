module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Defs

public section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem regular_image {f : ℂ → ℂ} {a : ℂ} {S : Set ℂ} (hs : S ∈ 𝓝 a)
    (ha : AnalyticAt ℂ f a) (hn : deriv f a ≠ 0) : f '' S ∈ 𝓝 (f a) := by
  -- BEGIN PROOF
  rw [← ha.hasStrictDerivAt.map_nhds_eq hn]
  exact Filter.image_mem_map hs
  -- END PROOF

end LeanLibrary.InouShishikuraDomain
