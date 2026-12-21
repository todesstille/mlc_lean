module

public import LeanLibrary.ComplexDynamics.NeutralCycles.Defs

public section

namespace LeanLibrary.NeutralCycles

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter LeanLibrary.PairedContraction

theorem double_defect {c : ℂ} {p : ℕ} {z d u : ℕ → ℂ}
    (h : Cycle c p z d) (hu : Adj p z u) :
    Defect c (poles p z) (form p z u) (∑ i ∈ Finset.range p, u (i+1)) := by
  -- BEGIN PROOF
  intro w hw hy
  let y := quadraticMap c w
  let F (i : ℕ) := polar (z i) (u i) y
  have hnext (i : ℕ) (hi : i < p) : y ≠ z (i + 1) := by
    intro heq
    apply hy
    rcases (Nat.succ_le_of_lt hi).lt_or_eq with hlt | he
    · exact ⟨i + 1, Finset.mem_range.mpr hlt, heq.symm⟩
    · exact ⟨0, Finset.mem_range.mpr h.pos, (heq.trans ((congrArg z he).trans h.close)).symm⟩
  have hclose : F p = F 0 := by
    change polar (z p) (u p) y = polar (z 0) (u 0) y
    rw [h.close, hu.1]
  have hcycle : (∑ i ∈ Finset.range p, F (i + 1)) = ∑ i ∈ Finset.range p, F i := by
    have htel := Finset.sum_range_sub F p
    rw [Finset.sum_sub_distrib, hclose, sub_self] at htel
    exact sub_eq_zero.mp htel
  have hsum : (∑ i ∈ Finset.range p, (2 * w) ^ 2 * (F (i + 1) - u (i + 1) / (y - c))) =
      ∑ i ∈ Finset.range p, (polar (z i) (u i) w + polar (z i) (u i) (-w)) := by
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    have hip := Finset.mem_range.mp hi
    have hne : quadraticMap c w ≠ quadraticMap c (z i) := by
      rw [← h.step i hip]
      exact hnext i hip
    simpa only [F, y, h.step i hip] using polar_push (h.nonzero i hip) (hu.2 i hip) hw hne
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcycle, ← Finset.sum_div,
    Finset.sum_add_distrib] at hsum
  exact hsum
  -- END PROOF

end LeanLibrary.NeutralCycles
