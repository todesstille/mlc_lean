module

public import LeanLibrary.ComplexDynamics.NestedPlaneHulls.Defs

public section

namespace LeanLibrary.NestedPlaneHulls

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua

theorem compact_hull {K : Set ℂ} (hk : IsCompact K) : IsCompact (filledHull K) := by
  -- BEGIN PROOF
  exact isCompact_iff_isClosed_bounded.mpr
    ⟨hk.isClosed.isClosed_filledHull, isBounded_filledHull.mpr hk.isBounded⟩
  -- END PROOF

end LeanLibrary.NestedPlaneHulls
