module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem loss_comparison {S T D B : Set ℂ} {H : ℂ → ℂ}
    (hint : IntegrableOn (fun w => ‖H w‖) D)
    (hs : MeasurableSet S) (ht : MeasurableSet T) (hb : MeasurableSet B)
    (hsd : S ⊆ D) (htd : T ⊆ D) (hbd : B ⊆ D) (hdis : Disjoint T B)
    (h : mass H S ≤ mass H T) :
    mass H B ≤ mass H (D \ S) := by
  -- BEGIN PROOF
  have hsub : T ∪ B ⊆ D := Set.union_subset htd hbd
  have hle : (∫ w in T ∪ B, ‖H w‖) ≤ ∫ w in D, ‖H w‖ :=
    setIntegral_mono_set hint (Eventually.of_forall (fun w ↦ norm_nonneg (H w)))
      (Eventually.of_forall (fun _ hw ↦ hsub hw))
  rw [setIntegral_union hdis hb (hint.mono_set htd) (hint.mono_set hbd)] at hle
  unfold mass at h ⊢
  rw [setIntegral_sdiff hs hint hsd]
  linarith
  -- END PROOF

end LeanLibrary.MultiplierRegularity
