module

public import LeanLibrary.ComplexDynamics.TransitionGerm.Defs

public section

namespace LeanLibrary.TransitionGerm

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

theorem open_accumulates {S : Set ℂ} {y : ℂ} (ho : IsOpen S) (hy : y ∈ closure S) :
    ∃ᶠ z in 𝓝[≠] y, z ∈ S := by
  -- BEGIN PROOF
  by_cases hm : y ∈ S
  · have hb : ∀ᶠ z in 𝓝 y, z ∈ S := ho.mem_nhds hm
    exact (hb.filter_mono nhdsWithin_le_nhds).frequently
  · have he : S \ {y} = S := by
      ext z
      simp only [Set.mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp]
      rintro hz rfl
      exact hm hz
    exact mem_closure_ne_iff_frequently_within.mp (he.symm ▸ hy)
  -- END PROOF

end LeanLibrary.TransitionGerm
