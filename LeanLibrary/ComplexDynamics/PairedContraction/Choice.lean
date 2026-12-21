module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem choose_scale {c : ℂ} {P B : Set ℂ} {D : ℝ → ℝ → Set ℂ} {R K m : ℝ}
    (h : CutFamily c P D) (hb : IsCompact B) (ho : B ⊆ Pᶜ) (hi : B ⊆ closedBall 0 R)
    (hk : 0 < K) (hm : 0 < m) (A C : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ B ⊆ D R (t + K*t^2) ∧
      (((t + K*t^2)^2 - t^2) * A) * (C / t^2) < m := by
  -- BEGIN PROOF
  have hs : Tendsto (fun t : ℝ ↦ t + K*t^2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ t + K*t^2) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hsmall := (layer_limit K A C).eventually (gt_mem_nhds hm)
  have hB := hs.eventually (h.outer R B hb ho hi)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one : Iio (1:ℝ) ∈ 𝓝 0)
  obtain ⟨t, htp, ht₁, htB, htm⟩ := (hpos.and (hlt.and (hB.and hsmall))).exists
  exact ⟨t, htp, ht₁.le, htB, htm⟩
  -- END PROOF

end LeanLibrary.PairedContraction
