module

public import LeanLibrary.ComplexDynamics.NestedPlaneHulls.Defs

public section

namespace LeanLibrary.NestedPlaneHulls

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua

theorem eventual_path {K : ℕ → Set ℂ} {L : Set ℂ} (ha : Antitone K) (hk : ∀ i, IsCompact (K i))
    (hl : IsCompact L) (hi : L ⊆ (⋂ i, K i)ᶜ) : ∃ i, L ⊆ (K i)ᶜ := by
  -- BEGIN PROOF
  obtain ⟨i, h⟩ := nested_neighborhood ha hk hl.isClosed.isOpen_compl (subset_compl_comm.mp hi)
  exact ⟨i, subset_compl_comm.mp h⟩
  -- END PROOF

end LeanLibrary.NestedPlaneHulls
