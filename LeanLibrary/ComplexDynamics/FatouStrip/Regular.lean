module

public import LeanLibrary.ComplexDynamics.FatouStrip.Defs

public section

namespace LeanLibrary.FatouStrip

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain

theorem coord_regular {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V) {z : ℂ} (hz : z ∈ P.region) :
    deriv P.coord z ≠ 0 := by
  -- BEGIN PROOF
  exact (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (P.holomorphic z hz)).mp
    ⟨P.region, P.openRegion.mem_nhds hz, P.left.injOn⟩
  -- END PROOF

end LeanLibrary.FatouStrip
