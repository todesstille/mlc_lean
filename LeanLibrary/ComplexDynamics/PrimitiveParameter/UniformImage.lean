module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem uniform_image {c : ℂ} {p : ℕ} {z : ℕ → ℂ} {K t : ℝ}
    (h : Marking c p z) (hb : ∀ i < p, ‖2 * z i‖ + 1 ≤ K)
    (ht : 0 < t) (ht' : t ≤ 1) :
    MapsTo (quadraticMap c) (holes p z (fun _ => 1) t)
      (holes p z (fun _ => 1) (K*t)) := by
  -- BEGIN PROOF
  intro w hw
  obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hw
  have hip := Finset.mem_range.mp hi
  have hv : ‖w - z i‖ < t := by
    simpa only [Metric.mem_ball, dist_eq_norm, mul_one] using hwi
  have hK : 0 < K := (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one).trans_le (hb i hip)
  have hdiff : quadraticMap c w - quadraticMap c (z i) =
      (w - z i) * (2 * z i + (w - z i)) := by
    rw [quadraticMap_def, quadraticMap_def]
    ring
  have hnorm : ‖2 * z i + (w - z i)‖ ≤ K :=
    (norm_add_le _ _).trans ((add_le_add le_rfl (hv.le.trans ht')).trans (hb i hip))
  have hnext : quadraticMap c w ∈ ball (z (i + 1)) (K * t * 1) := by
    rw [Metric.mem_ball, dist_eq_norm, h.step i hip, hdiff, norm_mul, mul_one, mul_comm K t]
    exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hv hK)
  rcases (Nat.succ_le_of_lt hip).lt_or_eq with hlt | he
  · exact mem_iUnion₂.mpr ⟨i + 1, Finset.mem_range.mpr hlt, hnext⟩
  · change i + 1 = p at he
    rw [he, h.close] at hnext
    exact mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr h.pos, hnext⟩
  -- END PROOF

end LeanLibrary.PrimitiveParameter
