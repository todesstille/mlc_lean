module

public import LeanLibrary.ComplexDynamics.PreprintInputs.First
public import LeanLibrary.ComplexDynamics.BoundedDropLimit.Result

/-! PreprintInputs — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PreprintInputs

open Complex Function Set Filter Metric Topology
open LeanLibrary.SatellitePlanes LeanLibrary.PhysicalTransfer LeanLibrary.PhysicalCriterion
open LeanLibrary.FixedCopyStart LeanLibrary.SatelliteShrinking LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.UniformCopyRate LeanLibrary.FiniteLimbScale LeanLibrary.DropCover
variable {d n i j : ℕ} {Q C T κ K B ρ L α : ℝ} {A : System} {P : Plane}

/-- The order matters: a single reading scale works for all the later
choices of the analytic constants in Part II. -/
theorem setup (hd : 1 ≤ d) (hs : ∀ i, 0 < i → i ≤ d → RotationUpper i 1) :
    ∃ (A : System) (B : ℝ), Inputs A d B := by
  obtain ⟨_,_,g⟩ := HybridBlockComparison.comparison
    (of_rotation one_pos (hs 1 one_pos hd)) 0
  exact fixed_inputs g hd hs

/-- Part II, Theorems A, B and the improved final jump. The near and
far loss hypotheses retain their original simultaneous quantifiers. -/
theorem part_two (hd : 2 ≤ d) (hs : ∀ i, 0 < i → i ≤ d → RotationUpper i 1) :
    ∃ A : System, ∀ {T κ α ρ K C Q : ℝ}, A.t⁻¹ ≤ T → 0 < κ → 2*κ ≤ 1/8 →
      0 ≤ α → α < ρ → ρ < 1 → LossBounds d Q T κ K C α →
      (∃ Q' c M : ℝ, 4 ≤ Q' ∧ 0 < c ∧ 0 < M ∧ UniformRate Q' c M) ∧
      (∃ Q' M : ℝ, 4 ≤ Q' ∧ 0 < M ∧
        RelativeAccuracy.Accuracy A d Q' M (DropPredecessors.span (4*K) ρ) ρ) ∧
      (∃ Q' M : ℝ, 4 ≤ Q' ∧ 0 < M ∧
        LastJumpAccuracy.Improved A d Q' M (DropPredecessors.span (4*K) ρ) ρ) := by
  obtain ⟨A,B,g⟩ := setup (by omega : 1 ≤ d) hs
  refine ⟨A,?_⟩
  intro T κ α ρ K C Q ht hp hl ha hr hr' losses
  exact ⟨theorem_A g hd ht hp hl ha (hr.trans hr') losses,
    RelativeAccuracy.theorem_B g (by omega) ht hp hl ha hr hr' losses,
    LastJumpAccuracy.corollary g hd ht hp hl ha hr hr' losses⟩

end LeanLibrary.PreprintInputs
