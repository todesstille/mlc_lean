module

public import LeanLibrary.ComplexDynamics.ExternalInfinity.Defs

public section

namespace LeanLibrary.ExternalInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries

theorem inverse_image_nhds {g : ℂ → ℂ} (ha : AnalyticAt ℂ (inverseValue g) 0)
    (hd : deriv (inverseValue g) 0 = 1) :
    inverseValue g '' unitBall ∈ 𝓝 (0 : ℂ) := by
  -- BEGIN PROOF
  have hn : deriv (inverseValue g) 0 ≠ 0 := hd.trans_ne one_ne_zero
  have hs : unitBall ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ zero_lt_one
  have he : inverseValue g 0 = 0 := zero_div _
  rw [← he, ← ha.hasStrictDerivAt.map_nhds_eq hn]
  exact Filter.image_mem_map hs
  -- END PROOF

end LeanLibrary.ExternalInfinity
