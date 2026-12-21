module

public import LeanLibrary.ComplexDynamics.NestedPlaneHulls.Defs

public section

namespace LeanLibrary.NestedPlaneHulls

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua

theorem outside_hull {K : Set ℂ} (hk : IsCompact K) : ∃ w, w ∉ filledHull K := by
  -- BEGIN PROOF
  exact TauCeti.nonempty_compl_filledHull hk.isBounded
  -- END PROOF

end LeanLibrary.NestedPlaneHulls
