module

public import LeanLibrary.ComplexDynamics.ReflectedParts.Defs

public section

namespace LeanLibrary.ReflectedParts

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.CollarLaurent

theorem reflection_regular {N : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (ha : DifferentiableAt ℂ (fun w : ℂ => N w⁻¹) (conj z)) :
    DifferentiableAt ℂ (mirrorPart N) z := by
  -- BEGIN PROOF
  have hd : DifferentiableAt ℂ (fun w : ℂ => conj (N ((conj w)⁻¹))) z :=
    DifferentiableAt.comp_semilinear₂
      (starL ℂ).toContinuousLinearMap (starL ℂ).toContinuousLinearMap
      (z := z) ha
  apply hd.congr_of_eventuallyEq
  have hn : ∀ᶠ w : ℂ in 𝓝 z, w ≠ 0 := continuousAt_id.eventually_ne hz
  filter_upwards [hn] with w hw
  simp [mirrorPart, mirrorPoint, hw]
  -- END PROOF

end LeanLibrary.ReflectedParts
