module

public import LeanLibrary.ComplexDynamics.ReflectedParts.Defs

public section

namespace LeanLibrary.ReflectedParts

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.CollarLaurent

theorem mirror_infinity : Tendsto mirrorPoint (𝓝[≠] (0 : ℂ)) (cocompact ℂ) := by
  -- BEGIN PROOF
  have hc : Tendsto (fun z : ℂ => conj z) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [map_zero] using
        (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0} : Set ℂ)ᶜ)] with z hz
      simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
      intro he
      exact hz (Complex.isometry_conj.injective (he.trans (map_zero _).symm))
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_nhdsNE_zero.comp hc
  -- END PROOF

end LeanLibrary.ReflectedParts
