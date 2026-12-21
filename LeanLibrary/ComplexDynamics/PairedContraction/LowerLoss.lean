module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem mass_loss_lower {c : ℂ} {P B : Set ℂ} {D : ℝ → ℝ → Set ℂ} {H : ℂ → ℂ} {R t s : ℝ}
    (h : CutFamily c P D) (hc : ContinuousOn H Pᶜ) (hi : Invariant c P H)
    (ht : 0 < t) (hs : t ≤ s) (hb : IsCompact B) (hB : B ⊆ D R s)
    (hdis : Disjoint (quadraticMap c ⁻¹' closedBall 0 R) B)
    (hk : IsCompact (quadraticMap c ⁻¹' D R s)) (hp : quadraticMap c ⁻¹' D R s ⊆ D R t) :
    mass H B ≤ mass H (D R t \ D R s) := by
  -- BEGIN PROOF
  have hspos := ht.trans_le hs
  have hD := h.compact R t ht
  have hS := h.compact R s hspos
  have hDP := h.avoids R t ht
  have hSP := h.avoids R s hspos
  have hSD := h.smaller R t s ht hs
  have hcontr := mass_contraction hi hSP (hc.mono hSP) hk (hc.mono (hp.trans hDP))
  exact loss_comparison ((hc.mono hDP).norm.integrableOn_compact hD)
    hS.measurableSet hk.measurableSet hb.measurableSet hSD hp (hB.trans hSD)
    (hdis.mono_left (preimage_mono (h.inside R s))) hcontr
  -- END PROOF

end LeanLibrary.PairedContraction
