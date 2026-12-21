module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem invariance_of_vanishing_sum {c : ℂ} {p : ℕ} {z u : ℕ → ℂ}
    (h : Marking c p z) (hu : Weights p z u)
    (hpush : ∀ i < p, ∀ w : ℂ, w ≠ 0 → quadraticMap c w ≠ z (i+1) →
      (2*w)^2 * (u (i+1) / (quadraticMap c w - z (i+1)) -
        u (i+1) / (quadraticMap c w - c)) = u i / (w - z i) + u i / (-w - z i))
    (hs : ∑ i ∈ Finset.range p, u (i+1) = 0) :
    Invariant c (poles p z) (simpleForm p z u) := by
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
  have hcorrection : (∑ i ∈ Finset.range p, u (i + 1) / (y - c)) = 0 := by
    rw [← Finset.sum_div, hs, zero_div]
  have hsum : (∑ i ∈ Finset.range p, (2 * w) ^ 2 * (F (i + 1) - u (i + 1) / (y - c))) =
      ∑ i ∈ Finset.range p, (u i / (w - z i) + u i / (-w - z i)) :=
    Finset.sum_congr rfl fun i hi =>
      hpush i (Finset.mem_range.mp hi) w hw (hnext i (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcycle, hcorrection, sub_zero,
    Finset.sum_add_distrib] at hsum
  exact hsum
  -- END PROOF

end LeanLibrary.PrimitiveParameter
