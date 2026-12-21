module

public import LeanLibrary.ComplexDynamics.TerminalPath.Result

/-! Part II Appendix A, Proposition A.1. A linear cumulative threshold independent of height. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LargeLastJump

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

open LeanLibrary.PhysicalCriterion LeanLibrary.TransferLoss
open LeanLibrary.ParentLogExpansion
variable {x y a L M X Y : ℂ} {Z D μ : ℝ} {l : ℕ}

open LeanLibrary.TerminalReciprocals

open LeanLibrary.TerminalTransfer

variable {p₀ : ℕ → ℕ} {v : ℕ → ℝ} {m : ℕ} {s : ℕ → ℝ}

open LeanLibrary.TerminalPath

open LeanLibrary.DropCover LeanLibrary.CopyLogScale

/-- b is the number of initial single straightening steps. -/
def W (P : Plane) (b : ℕ) := total (priceOne P) b

theorem W_one (P : Plane) (b : ℕ) : 1 ≤ W P b :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (price_one P i))

theorem singles (g : Singles P n A.C) (hb : b+1 < n) :
    LeanLibrary.TerminalPath.Path A P n b id (priceOne P) := by
  refine ⟨rfl,fun _ _ => Nat.lt_succ_self _,hb,fun i _ => price_one P i,?_⟩
  intro i hi
  exact g (i := i) (j := n-1) (by omega) (by omega)

theorem tail_start (h : Start d) :
    ∃ Q B : ℝ, 0 < B ∧ ∀ {P : Plane} {n b}, b+d = n → Signed P.angle n →
      High Q (P.drop b).angle d →
      Rlast P b n ≤ 8/P.q n ∧ Centered P b n B := by
  obtain ⟨Q,B,hb,hs⟩ := h
  refine ⟨Q,B,hb,?_⟩
  intro P n b he hu hq
  have hh : Signed (P.drop b).angle d := by
    intro i hi
    rw [P.angle_drop]
    exact hu _ (by omega)
  obtain ⟨hr,hc⟩ := hs (P.drop b).main hh hq (P.drop b).sectors d le_rfl
  rw [P.angle_drop,he] at hr hc
  unfold Rlast Plane.rad Centered Plane.X lastLog Plane.mark
  rw [show n-b = d by omega]
  exact ⟨hr.le,hc⟩

/-- The factor on the left of the jump test is chosen prior to d.
The threshold of the final window and its diameter coefficient can
depend on d. Only the last d+1 digits meet the extra threshold. -/
def Jump (A : System) (Q C : ℝ) (d : ℕ) (Qd M : ℝ) :=
  ∀ {P : Plane} {n b} {s : ℕ → ℝ}, b+d = n → Valid A P n →
    High Q P.angle n → High Qd (P.drop b).angle d →
    Estimates P.sectors n s A.R A.E A.t → Singles P n A.C →
    C*W P b ≤ P.q n → diam (levelLocus P.sectors n) ≤ M * W P b * s (n+1)

end LeanLibrary.LargeLastJump
