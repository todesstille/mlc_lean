module

public import LeanLibrary.ComplexDynamics.HybridBlockComparison.Result
public import LeanLibrary.ComplexDynamics.BoundedDropLimit.Result

/-! The published criteria with the comparison supplied. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PreprintInputs

open Complex Function Set Filter Metric Topology
open LeanLibrary.SatellitePlanes LeanLibrary.PhysicalTransfer LeanLibrary.PhysicalCriterion
open LeanLibrary.FixedCopyStart LeanLibrary.SatelliteShrinking LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.UniformCopyRate LeanLibrary.FiniteLimbScale LeanLibrary.DropCover
variable {d n i j : ℕ} {Q C T κ K B ρ L α : ℝ} {A : System} {P : Plane}

/-- The finite criterion uses only the first two angles to provide a
uniform comparison. Its starting bound is checked at the chosen cut. -/
theorem finite_criterion (hs : Start 1) :
    ∃ A : System, ∀ {P : Plane} {n b d : ℕ}, Valid A P n →
      2 ≤ d → b+d ≤ n → Seed A P b d n → (∀ i < b, bill P d i ≤ A.δ) →
      ∃ s, Estimates P.sectors n s A.R A.E A.t ∧
        P.rad 0 d n ≤ A.B / P.q d ∧
        P.X 0 n ⊆ closedBall (P.root (d-1)) (68*s d*(A.B/P.q d)) ∧
        diam (P.X 0 n) ≤ 136*s d*(A.B/P.q d) := by
  obtain ⟨_,_,g⟩ := HybridBlockComparison.comparison hs 0
  obtain ⟨A,_,_,s⟩ := g.system 0 0
  refine ⟨A,?_⟩
  intro P n b d h hd hn ht hb
  obtain ⟨t,he⟩ := A.estimates h.1 h.2
  exact ⟨t,he,finite h (s h) he hd hn ht hb⟩

/-- Only cofinally many starts are needed for the envelope case. -/
theorem envelope_criterion (hs : Start 1) (hh : ∀ m : ℕ, ∃ d ≥ m, Start d)
    (b : ℕ) (u : UnitTail (P.drop b)) (h : Envelope (P.drop b)) : Conclusion P := by
  obtain ⟨_,_,g⟩ := HybridBlockComparison.comparison hs 0
  obtain ⟨A,_,_,s⟩ := g.system 0 0
  exact envelope s hh b u h

/-- Part I, with the finite-height rotation upper bounds as the sole inputs.
Index 1 in the hypotheses corresponds to two angles. -/
theorem part_one (hs : RotationUpper 1 1) (hh : ∀ d ≥ 3, RotationUpper d 1) :
    ∃ δ > (0:ℝ), ∀ (P : Plane) (b : ℕ), UnitTail (P.drop b) →
      (Envelope (P.drop b) → Conclusion P) ∧
      (Grows (P.drop b) → Monotone (P.drop b).q → Conclusion P) ∧
      (Grows (P.drop b) →
        (∀ m : ℕ, ∃ d ≥ m, Tests (P.drop b) δ d) → Conclusion P) := by
  obtain ⟨_,_,g⟩ := HybridBlockComparison.comparison (of_rotation one_pos hs) 0
  obtain ⟨A,_,_,s⟩ := g.system 0 0
  have ht (d : ℕ) (hd : 3 ≤ d) := of_rotation (show 0 < d by omega) (hh d hd)
  have he (m : ℕ) : ∃ d ≥ m, Start d := ⟨m+3,by omega,ht _ (by omega)⟩
  refine ⟨A.δ,A.δ_pos,fun P b u => ?_⟩
  exact ⟨envelope s he b u,fun hg hm => envelope s he b u (monotone_envelope hm hg),
    fun hg => general s ht b u hg⟩

end LeanLibrary.PreprintInputs
