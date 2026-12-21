module

public import LeanLibrary.ComplexDynamics.InvertedExterior.Defs

public section

namespace LeanLibrary.InvertedExterior

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages

theorem domain_proper {K : Set ℂ} (h : FullContinuum K) : invDomain K ≠ univ := by
  -- BEGIN PROOF
  obtain ⟨w, hw, hw0⟩ := h.other
  intro he
  have hi : w⁻¹ ∈ invDomain K := he.symm ▸ mem_univ _
  rcases hi with hzero | hout
  · exact (inv_ne_zero hw0) hzero
  · exact hout (by simpa only [inv_inv] using hw)
  -- END PROOF

end LeanLibrary.InvertedExterior
