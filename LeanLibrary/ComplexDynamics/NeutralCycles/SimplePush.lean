module

public import LeanLibrary.ComplexDynamics.NeutralCycles.Defs

public section

namespace LeanLibrary.NeutralCycles

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter LeanLibrary.PairedContraction

theorem simple_defect {c : ℂ} {p : ℕ} {z u : ℕ → ℂ}
    (h : Marking c p z) (hu : Weights p z u) :
    Defect c (poles p z) (simpleForm p z u) (∑ i ∈ Finset.range p, u (i+1)) := by
  -- BEGIN PROOF
  intro w hw hy
  let y := quadraticMap c w
  let F (i : ℕ) := u i / (y - z i)
  have hnext (i : ℕ) (hi : i < p) : y ≠ z (i + 1) := by
    intro heq
    apply hy
    rcases (Nat.succ_le_of_lt hi).lt_or_eq with hlt | he
    · exact ⟨i + 1, Finset.mem_range.mpr hlt, heq.symm⟩
    · exact ⟨0, Finset.mem_range.mpr h.pos, (heq.trans ((congrArg z he).trans h.close)).symm⟩
  have hclose : F p = F 0 := by
    dsimp only [F]
    rw [h.close, hu.terminal, hu.start]
  have hcycle : (∑ i ∈ Finset.range p, F (i + 1)) = ∑ i ∈ Finset.range p, F i := by
    have htel := Finset.sum_range_sub F p
    rw [Finset.sum_sub_distrib, hclose, sub_self] at htel
    exact sub_eq_zero.mp htel
  have hsum : (∑ i ∈ Finset.range p, (2 * w) ^ 2 * (F (i + 1) - u (i + 1) / (y - c))) =
      ∑ i ∈ Finset.range p, (u i / (w - z i) + u i / (-w - z i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hip := Finset.mem_range.mp hi
    have hn := hnext i hip
    rw [h.step i hip] at hn
    have hterm := simple_push (hu.step i hip) hw hn
    rw [← h.step i hip] at hterm
    exact hterm
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcycle, ← Finset.sum_div,
    Finset.sum_add_distrib] at hsum
  exact hsum
  -- END PROOF

end LeanLibrary.NeutralCycles
