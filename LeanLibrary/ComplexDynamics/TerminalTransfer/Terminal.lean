module

public import LeanLibrary.ComplexDynamics.TerminalReciprocals.Result

/-! Part II, Appendix A. Transfer of the terminal mark on the entire copy. -/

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

/-- The final level is n. The multiplier can be neutral at the root. -/
def lastLog (P : Plane) (i n : ℕ) (x : ℂ) := log (P.mark i n x)

def Rlast (P : Plane) (i n : ℕ) := P.rad i n n

theorem last_ne (hx : x ∈ P.X i n) : lastLog P i n x ≠ 0 :=
  log_ne (P.drop i).main.2 le_rfl hx

theorem last_le (hx : x ∈ P.X i n) : ‖lastLog P i n x‖ ≤ Rlast P i n :=
  point_le (P.drop i).main.2 le_rfl hx

theorem last_attained (P : Plane) (i n : ℕ) :
    ∃ x ∈ P.X i n, ‖lastLog P i n x‖ = Rlast P i n :=
  (greatest (P.drop i).main.2 (P.drop i).sectors (le_refl (n-i))).1

structure Expansion (x a M : ℂ) (C Z : ℝ) : Prop where
  error : ‖scaled a M Z - x‖ ≤ C*‖x‖^2
  real : M.re ≤ C*(‖x‖/Z)^2
  displacement : ‖M-a‖ ≤ 4*‖x‖/Z^2

theorem expand_at (h : Valid A P (j+1)) (hi : i ≤ j) (hr : Rlast P i (j+1) ≤ A.t)
    (hx : x ∈ P.X i (j+1)) :
    Expansion (lastLog P i (j+1) x) (turnLog (P.angle j)) (log (P.mark i j x)) A.C (P.q j) := by
  have hh := h.tail (show i ≤ j+1 by omega)
  obtain ⟨s,e⟩ := A.estimates hh.1 hh.2
  unfold Rlast Plane.rad at hr
  unfold Plane.X at hx
  rw [Nat.sub_add_comm hi] at hr hx
  obtain ⟨he,_,hl,hd⟩ := e.previous (j-i) (j-i+1) le_rfl (by omega) hr x hx
  have ha : (P.drop i).angle (j-i) = P.angle j := by
    rw [P.angle_drop,Nat.add_sub_of_le hi]
  simp only [ha] at he hl hd
  unfold lastLog Plane.mark
  rw [Nat.sub_add_comm hi]
  exact ⟨he.trans (mul_le_mul_of_nonneg_right A.bound (sq_nonneg _)),
    hl.trans (mul_le_mul_of_nonneg_right A.bound (sq_nonneg _)),hd⟩

/-- Different lifts may be proposed at different points. The small
test identifies each of them with the principal lift. -/
structure Passage (A : System) (P : Plane) (i b j : ℕ) (Q t w : ℝ) : Prop where
  gate : Control A Q t
  valid : Valid A P (j+1)
  high : High Q P.angle (j+1)
  left : i < b
  right : b < j
  weight : 1 ≤ w
  pairs : Match P i b j (j+1) A.C w
  small : w*Rlast P b (j+1) ≤ allowance A.C t

end LeanLibrary.TerminalTransfer
