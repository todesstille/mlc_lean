module

public import LeanLibrary.ComplexDynamics.InvertedExterior.Defs

public section

namespace LeanLibrary.InvertedExterior

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages

theorem external_open {K : Set ℂ} (h : FullContinuum K)
    (hp : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ∉ invertRegion K) : IsOpen (invDomain K) := by
  -- BEGIN PROOF
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  by_cases he : z = 0
  · subst z
    filter_upwards [hp] with w hw
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    · exact Or.inr fun hi => hw ⟨hw0, hi⟩
  · have hz' : z = 0 ∨ z⁻¹ ∉ K := hz
    have hn : Kᶜ ∈ 𝓝 z⁻¹ := h.compact.isClosed.isOpen_compl.mem_nhds (hz'.resolve_left he)
    exact ((continuousAt_inv₀ he).tendsto.eventually hn).mono fun _ hw => Or.inr hw
  -- END PROOF

end LeanLibrary.InvertedExterior
