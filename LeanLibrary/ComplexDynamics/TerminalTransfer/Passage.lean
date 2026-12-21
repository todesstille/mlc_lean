module

public import LeanLibrary.ComplexDynamics.TerminalTransfer.Terminal

/-! TerminalTransfer — Passage. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalTransfer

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

theorem Passage.output (g : Passage A P i b j Q t w) : Rlast P b (j+1) ≤ t :=
  (le_mul_of_one_le_left (P.rad_pos b le_rfl).le g.weight).trans
    (g.small.trans (allowance_le A.one g.gate.pos))

theorem Passage.identify (g : Passage A P i b j Q t w) (hy : y ∈ P.X b (j+1))
    (h : Pair L (log (P.mark b j y)) D) (hd : D ≤ A.C*w^2) :
    ‖L‖ ≤ 1 ∧ ‖scaled (turnLog (P.angle j)) L (P.q j)‖ < t/2 := by
  have he := expand_at g.valid g.right.le (g.output.trans g.gate.read) hy
  exact enter h A.one g.weight hd (g.gate.high.trans (g.high j (by omega)).le)
    (unit_turn (g.valid.1 j (by omega))).2 g.gate.pos (g.gate.read.trans A.cap)
    he.real he.displacement ((mul_le_mul_of_nonneg_left (last_le hy)
      (zero_le_one.trans g.weight)).trans g.small)

theorem Passage.paired (g : Passage A P i b j Q t w) (hx : x ∈ P.X i (j+1)) :
    ∃ y ∈ P.X b (j+1), Linked (P.mark i j x) (log (P.mark b j y)) A.C w := by
  obtain ⟨y,hy,hh⟩ := g.pairs x hx
  exact ⟨y,hy,hh _ (exp_log (multiplier_ne (P.drop b).main.2
    (Nat.sub_le_sub_right (Nat.le_succ j) b) hy))⟩

theorem Passage.input (g : Passage A P i b j Q t w) : Rlast P i (j+1) < t := by
  apply g.gate.at_plane g.valid.1 g.high (g.left.trans g.right).le
  intro x hx
  obtain ⟨y,hy,L,D,hL,h,hd⟩ := g.paired hx
  exact ⟨L,hL,g.identify hy h hd⟩

/-- Appendix A, (R), for every pair admitted by the comparison,
including a possible final neutral root. -/
theorem Passage.bound (g : Passage A P i b j Q t w)
    (hx : x ∈ P.X i (j+1)) (hy : y ∈ P.X b (j+1))
    (hl : Linked (P.mark i j x) (log (P.mark b j y)) A.C w) :
    ‖(lastLog P i (j+1) x)⁻¹ - (lastLog P b (j+1) y)⁻¹‖ ≤ fee A.C*w := by
  have he := expand_at g.valid (g.left.trans g.right).le
    (g.input.le.trans g.gate.read) hx
  have hf := expand_at g.valid g.right.le (g.output.trans g.gate.read) hy
  obtain ⟨L,D,heq,h,hd⟩ := hl
  have he' : log (P.mark i j x) = L := by
    rw [← heq,small_log (g.identify hy h hd).1]
  rw [← he'] at h
  have hc := zero_le_one.trans A.one
  exact reciprocal h A.one g.weight hd (P.q_pos j) (last_ne hx) (last_ne hy)
    he.error hf.error
    ((mul_le_mul_of_nonneg_left ((last_le hx).trans g.input.le) hc).trans g.gate.small)
    ((mul_le_mul_of_nonneg_left ((last_le hy).trans g.output) hc).trans g.gate.small)
    he.real hf.real

end LeanLibrary.TerminalTransfer
