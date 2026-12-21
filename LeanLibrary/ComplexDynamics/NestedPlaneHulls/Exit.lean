module

public import LeanLibrary.ComplexDynamics.NestedPlaneHulls.Defs

public section

namespace LeanLibrary.NestedPlaneHulls

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua

theorem exit_by_path {K L : Set ℂ} {z w : ℂ} (hl : IsConnected L) (hi : L ⊆ Kᶜ)
    (hz : z ∈ L) (hw : w ∈ L) (he : w ∉ filledHull K) : z ∉ filledHull K := by
  -- BEGIN PROOF
  have hm := hl.isPreconnected.subset_connectedComponentIn hz hi hw
  exact fun hzK => he ((mem_filledHull_iff_of_mem_connectedComponentIn hm).mpr hzK)
  -- END PROOF

end LeanLibrary.NestedPlaneHulls
