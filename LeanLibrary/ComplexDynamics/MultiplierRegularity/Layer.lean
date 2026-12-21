module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem layer_area {p : ℕ} {z : ℕ → ℂ} {r : ℕ → ℝ} {R t s : ℝ}
    (hr : ∀ i < p, 0 < r i) (ht : 0 < t) (hs : t ≤ s)
    (ha : ∀ i < p, volume.real (ball (z i) (s*r i) \ ball (z i) (t*r i)) =
      (s^2 - t^2) * (Real.pi * (r i)^2)) :
    volume.real (cut p z r R t \ cut p z r R s) ≤
      (s^2 - t^2) * ∑ i ∈ Finset.range p, Real.pi * (r i)^2 := by
  -- BEGIN PROOF
  let A (i : ℕ) := ball (z i) (s * r i) \ ball (z i) (t * r i)
  let U := ⋃ i ∈ Finset.range p, A i
  let K := ⋃ i ∈ Finset.range p, closedBall (z i) (s * r i)
  have hsub : cut p z r R t \ cut p z r R s ⊆ U := by
    intro w hw
    have hlarge : w ∈ holes p z r s := by
      by_contra hn
      exact hw.2 ⟨hw.1.1, hn⟩
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hlarge
    refine mem_iUnion₂.mpr ⟨i, hi, hwi, ?_⟩
    intro hsmall
    exact hw.1.2 (mem_iUnion₂.mpr ⟨i, hi, hsmall⟩)
  have hUK : U ⊆ K := by
    intro w hw
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨i, hi, ball_subset_closedBall hwi.1⟩
  have hK : IsCompact K := Finset.isCompact_biUnion _ fun _ _ => isCompact_closedBall _ _
  calc
    volume.real (cut p z r R t \ cut p z r R s) ≤ volume.real U :=
      measureReal_mono hsub (measure_ne_top_of_subset hUK hK.measure_ne_top)
    _ ≤ ∑ i ∈ Finset.range p, volume.real (A i) := measureReal_biUnion_finset_le _ _
    _ = ∑ i ∈ Finset.range p, (s ^ 2 - t ^ 2) * (Real.pi * (r i) ^ 2) :=
      Finset.sum_congr rfl fun i hi => ha i (Finset.mem_range.mp hi)
    _ = _ := (Finset.mul_sum _ _ _).symm
  -- END PROOF

end LeanLibrary.MultiplierRegularity
