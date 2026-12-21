module

public import LeanLibrary.ComplexDynamics.InvertedExterior.Defs

public section

namespace LeanLibrary.InvertedExterior

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages

theorem inversion_open {B : Set ℂ} (ho : IsOpen B) : IsOpen (invertRegion B) := by
  -- BEGIN PROOF
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hn : ∀ᶠ w : ℂ in 𝓝 z, w ≠ 0 :=
    (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.mem_nhds (fun h => hz.1 (mem_singleton_iff.mp h))
  have hi : ∀ᶠ w : ℂ in 𝓝 z, w⁻¹ ∈ B := (continuousAt_inv₀ hz.1).tendsto.eventually (ho.mem_nhds hz.2)
  exact hn.and hi
  -- END PROOF

end LeanLibrary.InvertedExterior
