module

public import LeanLibrary.ComplexDynamics.EscapePaths.Result
public import LeanLibrary.ComplexDynamics.BoundedDropLimit.Result
public import LeanLibrary.ComplexDynamics.DirichletLoss.Result
public import LeanLibrary.ComplexDynamics.StandardTraceIntegral.Result
public import LeanLibrary.ComplexDynamics.TerminalGuarantees.Result

/-!
# Part II · A finite criterion for uniform shrinking

`LossBounds` contains both hypotheses of §2.4. The estimates below have
a common reading threshold fixed before the loss constants. The large
last jump in Proposition A.1 is independent of these two hypotheses.
-/

public section
noncomputable section

namespace MlcLean.Paper2

open Complex Filter Metric Set Topology
open LeanLibrary
open LeanLibrary.EscapePaths LeanLibrary.SatellitePlanes
open LeanLibrary.PhysicalTransfer LeanLibrary.UniformCopyRate
open LeanLibrary.TowerCriticalVisits LeanLibrary.FixedCopyStart
open LeanLibrary.ReadingPhysicalMarks LeanLibrary.LargeLastJump
open LeanLibrary.SatelliteShrinking

/-- Theorems A and B and the improved bound of Corollary A.2, at the
published exponents. The unrestricted exponent version is `second_paper`. -/
theorem estimates {d : ℕ} (hd : 4 ≤ d) :
    ∃ A : System, ∀ {T κ K C Q : ℝ}, A.t⁻¹ ≤ T → 0 < κ → 2*κ ≤ 1/8 →
      LossBounds d Q T κ K C (3/4) →
      (∃ Q' c M : ℝ, 4 ≤ Q' ∧ 0 < c ∧ 0 < M ∧ UniformRate Q' c M) ∧
      (∃ Q' M : ℝ, 4 ≤ Q' ∧ 0 < M ∧
        RelativeAccuracy.Accuracy A d Q' M (DropPredecessors.span (4*K) (7/8)) (7/8)) ∧
      (∃ Q' M : ℝ, 4 ≤ Q' ∧ 0 < M ∧
        LastJumpAccuracy.Improved A d Q' M (DropPredecessors.span (4*K) (7/8)) (7/8)) := by
  obtain ⟨A,h⟩ := EscapePaths.second_paper (show 2 ≤ d by omega)
  refine ⟨A,?_⟩
  intro T κ K C Q ht hp hl g
  exact h ht hp hl (by norm_num) (by norm_num : (3/4:ℝ) < 7/8) (by norm_num) g

/-- All Part I inputs used by the estimates and their corollaries. -/
theorem inputsAt {d : ℕ} (hd : 0 < d) :
    ∃ (A : System) (B : ℝ), Inputs A d B := by
  obtain ⟨_,_,g⟩ := block_comparison 0
  exact UniformCopyRate.inputs g hd (fun i _ => fixed_size i)

/-- Proposition A.1. Here k = d+1, the common jump constant is chosen
before k, and only the last k denominators meet the extra threshold. -/
theorem lastJump :
    ∃ (A : System) (Q₀ C₀ : ℝ), 0 < C₀ ∧
      ∀ d ≥ 2, ∃ Qd M : ℝ, 0 < M ∧
        ∀ {P : Plane} {n b}, b+d = n → Signed P.angle n →
          High Q₀ P.angle n → High Qd (P.drop b).angle d →
          ∃ s, Estimates P.sectors n s A.R A.E A.t ∧
          (C₀*W P b ≤ P.q n → diam (levelLocus P.sectors n) ≤ M * W P b * s (n+1)) := by
  obtain ⟨_,_,g⟩ := block_comparison 0
  obtain ⟨A,Q,C,hc,jump⟩ := LargeLastJump.proposition g
  exact ⟨A,Q,C,hc,fun d hd => jump d hd (fixed_start d (by omega))⟩

/-- Corollary A.2 for bounded drops. Arbitrarily large upward jumps
are allowed. The threshold H precedes the choice of drop bound D. -/
theorem boundedDropLimit {d : ℕ} (hd : 1 ≤ d) :
    ∃ A : System, ∀ {T κ K C Q α : ℝ}, A.t⁻¹ ≤ T → 0 < κ → 2*κ ≤ 1/8 →
      0 ≤ α → α < 1 → LossBounds d Q T κ K C α →
      ∃ H ≥ (4:ℝ), ∀ D ≥ (1:ℝ), ∀ P : Plane, UnitTail P → (∀ i, H < P.q i) →
        (∀ n, BoundedDropMass.Drops P.q D n) → Grows P →
        LastJumpAccuracy.Asymptotic P := by
  obtain ⟨A,_,g⟩ := inputsAt hd
  refine ⟨A,?_⟩
  intro T κ K C Q α ht hp hl ha hr losses
  exact BoundedDropLimit.corollary g hd ht hp hl ha hr losses
    (fun l => ⟨l+1, by omega, fixed_start _ (by omega)⟩)

export LeanLibrary.EscapePaths (second_paper)
export LeanLibrary.UniformCopyRate (local_tail)
export LeanLibrary.PhysicalDirichlet (on_chart)
export LeanLibrary.StandardTraceIntegral (summed)
export LeanLibrary.TerminalGuarantees (far)

end MlcLean.Paper2
