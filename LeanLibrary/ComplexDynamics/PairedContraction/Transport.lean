module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem cycle_transport {c : ℂ} {p : ℕ} {z d : ℕ → ℂ} (h : Cycle c p z d) (hd : ‖d p‖ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ R t L : ℝ, 0 < t → K ≤ L →
      quadraticMap c ⁻¹' closedBall 0 R ⊆ closedBall 0 R →
      IsCompact (quadraticMap c ⁻¹' cycleCut p z d R (t + L*t^2)) ∧
      quadraticMap c ⁻¹' cycleCut p z d R (t + L*t^2) ⊆ cycleCut p z d R t := by
  -- BEGIN PROOF
  obtain ⟨K, hK, hbound⟩ := transport_bound h
  refine ⟨K, hK, ?_⟩
  intro R t L ht hKL hR
  have hr (i : ℕ) (hi : i < p) : 0 < ‖d i‖ := norm_pos_iff.mpr (h.regular i hi.le)
  have hs : 0 < t + L * t ^ 2 :=
    add_pos_of_pos_of_nonneg ht (mul_nonneg (hK.le.trans hKL) (sq_nonneg t))
  have hm := holes_image h hd hs (fun i hi => by
    rw [h.step i hi]
    apply disk_image (hr i hi) ht _ ((hbound i hi).trans
      (mul_le_mul_of_nonneg_right hKL (norm_nonneg _)))
    rw [h.chain i hi, norm_mul])
  exact preimage_cut hR hm (cut_data (z := z) (R := R) hr hs le_rfl).1
  -- END PROOF

end LeanLibrary.PairedContraction
