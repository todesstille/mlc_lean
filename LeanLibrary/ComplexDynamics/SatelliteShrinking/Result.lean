module

public import LeanLibrary.ComplexDynamics.SatelliteShrinking.Conclusion

/-! SatelliteShrinking — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteShrinking

open Complex Function Set Filter Metric Topology

open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks

open LeanLibrary.RationalSatelliteChains LeanLibrary.FixedCopyStart LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.CardioidPortrait LeanLibrary.MandelbrotConnected
variable {n k b d : ℕ} {Q C w R E t B : ℝ}

open LeanLibrary.SatellitePlanes

variable {P : Plane}

open LeanLibrary.PhysicalTransfer

variable {A : System} {δ : ℝ}

open LeanLibrary.PhysicalCriterion

/-- The two remaining inputs for Part I are named separately. For the
monotone theorem and the maximum test it is sufficient to control an
unbounded sequence of fixed heights, without any control of Q(d). -/
theorem envelope_criterion (g : Across Q C)
    (hs : ∀ m : ℕ, ∃ d ≥ m, LeanLibrary.FiniteLimbScale.RotationUpper d 1)
    (b : ℕ) (u : UnitTail (P.drop b)) (h : Envelope (P.drop b)) : Conclusion P := by
  obtain ⟨A,_,_,s⟩ := g.system 0 0
  apply envelope s _ b u h
  intro m
  obtain ⟨d,hd,ht⟩ := hs (m+1)
  exact ⟨d,by omega,of_rotation (by omega) ht⟩

theorem monotone_criterion (g : Across Q C)
    (hs : ∀ m : ℕ, ∃ d ≥ m, LeanLibrary.FiniteLimbScale.RotationUpper d 1)
    (b : ℕ) (u : UnitTail (P.drop b)) (hg : Grows (P.drop b))
    (h : Monotone (P.drop b).q) : Conclusion P :=
  envelope_criterion g hs b u (monotone_envelope h hg)

/-- The statements used in the paper with the full comparison and
the bounded-height limb theorem left as explicit hypotheses. -/
theorem part_one (g : Across Q C)
    (hs : ∀ d ≥ 3, LeanLibrary.FixedDepth.Estimate (d+1) 1) :
    ∃ δ > (0:ℝ), ∀ (P : Plane) (b : ℕ), UnitTail (P.drop b) →
      (Envelope (P.drop b) → Conclusion P) ∧
      (Grows (P.drop b) → Monotone (P.drop b).q → Conclusion P) ∧
      (Grows (P.drop b) →
        (∀ m : ℕ, ∃ d ≥ m, Tests (P.drop b) δ d) → Conclusion P) := by
  obtain ⟨A,_,_,s⟩ := g.system 0 0
  have hh (d : ℕ) (hd : 3 ≤ d) := of_kapiamba (show 0 < d by omega) (hs d hd)
  have he (m : ℕ) : ∃ d ≥ m, Start d := ⟨m+3,by omega,hh _ (by omega)⟩
  refine ⟨A.δ,A.δ_pos,fun P b u => ?_⟩
  exact ⟨envelope s he b u,fun hg hm => envelope s he b u (monotone_envelope hm hg),
    fun hg => general s hh b u hg⟩

end LeanLibrary.SatelliteShrinking
