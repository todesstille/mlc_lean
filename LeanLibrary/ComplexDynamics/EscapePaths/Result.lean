module

public import LeanLibrary.ComplexDynamics.EscapePaths.BothCrossings

/-! The fixed-height input and its consequences for the satellite-copy papers.
The finite-height constant may depend on the height. The signs are free,
and later digits are unrestricted in the finite estimates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths

open Complex Function Set Filter Metric Topology
open LeanLibrary.FixedCopyStart LeanLibrary.SatelliteCrossing
open LeanLibrary.SatellitePlanes LeanLibrary.PhysicalTransfer LeanLibrary.PhysicalCriterion
open LeanLibrary.SatelliteShrinking LeanLibrary.ReadingPhysicalMarks LeanLibrary.UniformCopyRate

theorem fixed_size (d : ℕ) : Size d := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · exact size_of_bound FiniteLimbScale.primary
  exact (supply d hd).size_bound

theorem fixed_start (d : ℕ) (hd : 0 < d) : Start d :=
  (supply d hd).start hd

theorem block_comparison (Q : ℝ) :
    ∃ Q' ≥ Q, Across Q' (WindowProducts.factor ^ 2) :=
  SatelliteCrossing.comparison (supply 1 one_pos) Q

/-- All three conclusions for the first paper with the same threshold.
The conclusion includes shrinking, singleton intersection, local
connectivity at the point, and their versions after fixed tuning. -/
theorem first_paper :
    ∃ δ > (0:ℝ), ∀ (P : Plane) (b : ℕ), UnitTail (P.drop b) →
      (Envelope (P.drop b) → Conclusion P) ∧
      (Grows (P.drop b) → Monotone (P.drop b).q → Conclusion P) ∧
      (Grows (P.drop b) →
        (∀ m : ℕ, ∃ d ≥ m, Tests (P.drop b) δ d) → Conclusion P) :=
  SatelliteCrossing.first_paper (supply 1 one_pos) (fun d hd => supply d (by omega))

/-- The fixed-height input is also discharged for the second paper.
Its explicit analytic loss assumptions are retained. -/
theorem second_paper {d : ℕ} (hd : 2 ≤ d) :
    ∃ A : System, ∀ {T κ α ρ K C Q : ℝ}, A.t⁻¹ ≤ T → 0 < κ → 2*κ ≤ 1/8 →
      0 ≤ α → α < ρ → ρ < 1 → LossBounds d Q T κ K C α →
      (∃ Q' c M : ℝ, 4 ≤ Q' ∧ 0 < c ∧ 0 < M ∧ UniformRate Q' c M) ∧
      (∃ Q' M : ℝ, 4 ≤ Q' ∧ 0 < M ∧
        RelativeAccuracy.Accuracy A d Q' M (DropPredecessors.span (4*K) ρ) ρ) ∧
      (∃ Q' M : ℝ, 4 ≤ Q' ∧ 0 < M ∧
        LastJumpAccuracy.Improved A d Q' M (DropPredecessors.span (4*K) ρ) ρ) :=
  SatelliteCrossing.second_paper hd (fun i hi _ => supply i hi)

end LeanLibrary.EscapePaths
