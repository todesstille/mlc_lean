module

public import LeanLibrary.ComplexDynamics.FirstBadScale.Defs

public section

namespace LeanLibrary.FirstBadScale

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding

theorem first_failure {g : ℂ → ℂ} {ε T : ℝ}
    (h : ∃ n : ℕ, ¬ goodRange g (T/2^n) T ε) :
    ∃ n : ℕ, goodRange g (T/2^n) T ε ∧ ¬ goodRange g (T/2^(n+1)) T ε := by
  -- BEGIN PROOF
  classical
  have hzero : goodRange g (T / 2^0) T ε := by
    intro u hu t s ht hts hs
    simp only [pow_zero, div_one] at ht
    exact (hs.not_ge (ht.trans hts)).elim
  have hbad := Nat.find_spec h
  cases hidx : Nat.find h with
  | zero =>
      rw [hidx] at hbad
      exact (hbad hzero).elim
  | succ n =>
      rw [hidx] at hbad
      refine ⟨n, Classical.not_not.mp (Nat.find_min h ?_), hbad⟩
      rw [hidx]
      exact Nat.lt_succ_self n
  -- END PROOF

end LeanLibrary.FirstBadScale
