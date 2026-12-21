module

public import LeanLibrary.ComplexDynamics.SatelliteCrossing.Start
public import LeanLibrary.ComplexDynamics.StripCuts.Result

/-! SatelliteCrossing — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteCrossing

open Complex Function Set Filter Metric Topology
open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BlockFraction
open LeanLibrary.HighTypeLimb LeanLibrary.RotationSheets LeanLibrary.RotationTree
open LeanLibrary.LiftedFamily LeanLibrary.DigitChart LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.RationalSatelliteChains
open LeanLibrary.SatelliteNesting LeanLibrary.PhysicalDiskTower
open LeanLibrary.FixedCopyStart LeanLibrary.PrimaryCascade LeanLibrary.LimbParameterTransfer
variable {ang : ℕ → ℚ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ}
variable {n d : ℕ} {m : ℤ} {θ : ℚ} {R C K r B : ℝ} {a b z : ℂ}
variable {P F : ℂ → ℂ} {γ : ℝ → ℂ} {S : Set ℂ}
open LeanLibrary.FiniteLimbScale LeanLibrary.LimbSheets LeanLibrary.ClosedWake
open LeanLibrary.TowerBarrier LeanLibrary.MarkedWake LeanLibrary.BottomCut

open LeanLibrary.SatellitePlanes LeanLibrary.PhysicalTransfer LeanLibrary.PhysicalCriterion
open LeanLibrary.SatelliteShrinking LeanLibrary.ReadingPhysicalMarks LeanLibrary.UniformCopyRate

theorem comparison (g : Supply 1) (Q : ℝ) :
    ∃ Q' ≥ Q, Across Q' (WindowProducts.factor ^ 2) :=
  HybridBlockComparison.comparison (g.start one_pos) Q

theorem first_paper (hs : Supply 1) (hh : ∀ d ≥ 3, Supply d) :
    ∃ δ > (0:ℝ), ∀ (P : Plane) (b : ℕ), UnitTail (P.drop b) →
      (Envelope (P.drop b) → Conclusion P) ∧
      (Grows (P.drop b) → Monotone (P.drop b).q → Conclusion P) ∧
      (Grows (P.drop b) →
        (∀ m : ℕ, ∃ d ≥ m, Tests (P.drop b) δ d) → Conclusion P) := by
  obtain ⟨_,_,g⟩ := comparison hs 0
  obtain ⟨A,_,_,s⟩ := g.system 0 0
  have ht (d : ℕ) (hd : 3 ≤ d) := (hh d hd).start (by omega)
  have he (m : ℕ) : ∃ d ≥ m, Start d := ⟨m+3,by omega,ht _ (by omega)⟩
  refine ⟨A.δ,A.δ_pos,fun P b u => ?_⟩
  exact ⟨envelope s he b u,fun hg hm => envelope s he b u (monotone_envelope hm hg),
    fun hg => general s ht b u hg⟩

theorem second_paper (hd : 2 ≤ d) (hs : ∀ i, 0 < i → i ≤ d → Supply i) :
    ∃ A : System, ∀ {T κ α ρ K C Q : ℝ}, A.t⁻¹ ≤ T → 0 < κ → 2*κ ≤ 1/8 →
      0 ≤ α → α < ρ → ρ < 1 → LossBounds d Q T κ K C α →
      (∃ Q' c M : ℝ, 4 ≤ Q' ∧ 0 < c ∧ 0 < M ∧ UniformRate Q' c M) ∧
      (∃ Q' M : ℝ, 4 ≤ Q' ∧ 0 < M ∧
        RelativeAccuracy.Accuracy A d Q' M (DropPredecessors.span (4*K) ρ) ρ) ∧
      (∃ Q' M : ℝ, 4 ≤ Q' ∧ 0 < M ∧
        LastJumpAccuracy.Improved A d Q' M (DropPredecessors.span (4*K) ρ) ρ) := by
  obtain ⟨_,_,hc⟩ := comparison (hs 1 one_pos (by omega)) 0
  have hall (i : ℕ) (hi : i ≤ d) : Size i := by
    rcases Nat.eq_zero_or_pos i with rfl|hp
    · exact size_of_bound FiniteLimbScale.primary
    exact (hs i hp hi).size_bound
  obtain ⟨A,B,g⟩ := inputs hc (by omega : 0 < d) hall
  refine ⟨A,?_⟩
  intro T κ α ρ K C Q ht hp hl ha hr hr' losses
  exact ⟨theorem_A g hd ht hp hl ha (hr.trans hr') losses,
    RelativeAccuracy.theorem_B g (by omega) ht hp hl ha hr hr' losses,
    LastJumpAccuracy.corollary g hd ht hp hl ha hr hr' losses⟩

end LeanLibrary.SatelliteCrossing
