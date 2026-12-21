module

public import LeanLibrary.ComplexDynamics.NestedPlaneHulls.Defs

public section

namespace LeanLibrary.NestedPlaneHulls

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua

theorem hull_path {K : ℕ → Set ℂ} {z w : ℂ} (hk : ∀ i, IsCompact (K i))
    (hf : IsConnected (⋂ i, K i)ᶜ) (hz : z ∉ ⋂ i, K i) (hw : w ∉ filledHull (K 0)) :
    ∃ L : Set ℂ, IsCompact L ∧ IsConnected L ∧ L ⊆ (⋂ i, K i)ᶜ ∧ z ∈ L ∧ w ∈ L := by
  -- BEGIN PROOF
  exact compact_path (isClosed_iInter (fun i => (hk i).isClosed)).isOpen_compl hf hz
    (fun h => hw (subset_filledHull (Set.mem_iInter.mp h 0)))
  -- END PROOF

end LeanLibrary.NestedPlaneHulls
