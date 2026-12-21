module

public import LeanLibrary.ComplexDynamics.ReflectedParts.Defs

public section

namespace LeanLibrary.ReflectedParts

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.CollarLaurent

theorem reflection_continuous {N : ℂ → ℂ} (hn : Tendsto N (cocompact ℂ) (𝓝 0))
    (hm : Tendsto mirrorPoint (𝓝[≠] (0 : ℂ)) (cocompact ℂ)) :
    ContinuousAt (mirrorPart N) 0 := by
  -- BEGIN PROOF
  have h0 : mirrorPart N 0 = 0 := by simp [mirrorPart]
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, h0]
  have hc : Tendsto (fun z => conj (N (mirrorPoint z))) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using
      (Complex.continuous_conj.tendsto (0 : ℂ)).comp (hn.comp hm)
  refine Tendsto.congr' ?_ hc
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0}ᶜ : Set ℂ))] with z hz
  have hnz : z ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hz
  simp [mirrorPart, hnz]
  -- END PROOF

end LeanLibrary.ReflectedParts
