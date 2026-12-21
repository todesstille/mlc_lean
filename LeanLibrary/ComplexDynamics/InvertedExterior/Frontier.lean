module

public import LeanLibrary.ComplexDynamics.InvertedExterior.Defs

public section

namespace LeanLibrary.InvertedExterior

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages

theorem invert_frontier {B : Set ℂ}
    (hp : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ∉ invertRegion B) :
    frontier (invertRegion B) ⊆ invertRegion (frontier B) := by
  -- BEGIN PROOF
  intro z hz
  have hn : z ≠ 0 := by
    rintro rfl
    exact (mem_closure_iff_frequently.mp hz.1) hp
  have hc : ContinuousAt (fun w : ℂ => w⁻¹) z := continuousAt_inv₀ hn
  have hB : (fun w : ℂ => w⁻¹) '' invertRegion B ⊆ B := by
    rintro w ⟨y, hy, rfl⟩
    exact hy.2
  refine ⟨hn, closure_mono hB (mem_closure_image hc hz.1), ?_⟩
  intro hi
  apply hz.2
  apply mem_interior_iff_mem_nhds.mpr
  have h0 : ∀ᶠ w : ℂ in 𝓝 z, w ≠ 0 := continuousAt_id.eventually_ne hn
  exact h0.and (hc.tendsto.eventually (mem_interior_iff_mem_nhds.mp hi))
  -- END PROOF

end LeanLibrary.InvertedExterior
