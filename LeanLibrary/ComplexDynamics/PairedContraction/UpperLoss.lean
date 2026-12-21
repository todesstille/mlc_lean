module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem mass_loss_upper {c : ℂ} {P : Set ℂ} {D : ℝ → ℝ → Set ℂ} {H : ℂ → ℂ} {R t s C A : ℝ}
    (h : CutFamily c P D) (hc : ContinuousOn H Pᶜ)
    (ht : 0 < t) (hs : t ≤ s) (hC : 0 ≤ C)
    (hb : ∀ w ∈ D R t, ‖H w‖ ≤ C / t^2)
    (ha : volume.real (D R t \ D R s) ≤ (s^2 - t^2)*A) :
    mass H (D R t \ D R s) ≤ ((s^2 - t^2)*A) * (C / t^2) := by
  -- BEGIN PROOF
  have hbound := mass_bound (h.compact R t ht) (h.compact R s (ht.trans_le hs)).measurableSet
    (hc.mono (h.avoids R t ht)) hb
  exact hbound.trans (mul_le_mul_of_nonneg_right ha (by positivity))
  -- END PROOF

end LeanLibrary.PairedContraction
