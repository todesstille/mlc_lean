module

public import LeanLibrary.ComplexDynamics.DiskRadical.Defs

public section

namespace LeanLibrary.DiskRadical

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem root_differentiable {g F : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (hc : ContinuousAt F z)
    (hn : F z + F z ≠ 0)
    (hs : ∀ᶠ w in 𝓝 z, slope F z w = slope g z w / (F w + F z)) :
    DifferentiableAt ℂ F z := by
  -- BEGIN PROOF
  have hd := hg.differentiableAt.hasDerivAt.tendsto_slope
  have ht : Tendsto (fun w => F w + F z) (𝓝[≠] z) (𝓝 (F z + F z)) :=
    (hc.tendsto.add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have he : slope F z =ᶠ[𝓝[≠] z] (fun w => slope g z w / (F w + F z)) :=
    hs.filter_mono nhdsWithin_le_nhds
  have hlim := hd.div ht hn
  exact (hasDerivAt_iff_tendsto_slope.mpr (hlim.congr' he.symm)).differentiableAt
  -- END PROOF

end LeanLibrary.DiskRadical
