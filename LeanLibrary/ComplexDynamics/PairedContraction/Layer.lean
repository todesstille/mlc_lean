module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem cycle_layer {c : ℂ} {p : ℕ} {z d : ℕ → ℂ} (h : Cycle c p z d) :
    ∃ A : ℝ, ∀ R t s : ℝ, 0 < t → t ≤ s →
      volume.real (cycleCut p z d R t \ cycleCut p z d R s) ≤ (s^2 - t^2) * A := by
  -- BEGIN PROOF
  have hr (i : ℕ) (hi : i < p) : 0 < ‖d i‖ := norm_pos_iff.mpr (h.regular i hi.le)
  refine ⟨∑ i ∈ Finset.range p, Real.pi * ‖d i‖^2, fun R t s ht hts ↦ ?_⟩
  exact layer_area (z := z) (R := R) hr ht hts
    (fun i hi ↦ annulus_area (z i) ht hts (hr i hi))
  -- END PROOF

end LeanLibrary.PairedContraction
