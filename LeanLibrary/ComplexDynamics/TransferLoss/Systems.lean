module

public import LeanLibrary.ComplexDynamics.TransferLoss.Walk

/-! TransferLoss — Systems. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransferLoss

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

open LeanLibrary.SatelliteShrinking

variable {q D : ℕ → ℝ} {a : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {m N : ℕ}

/-- Reciprocal radius at absolute level j on the copy of length n+1
in plane i. -/
def U (P : Plane) (n i j : ℕ) := (P.rad i j n)⁻¹

theorem u_bound (P : Plane) (i : ℕ) (hj : j ≤ n) (hb : 0 < B) :
    P.q j / B ≤ U P n i j ↔ P.rad i j n ≤ B / P.q j := by
  rw [U,le_inv_comm₀ (div_pos (P.q_pos j) hb) (P.rad_pos i hj),inv_div]

theorem starts (hs : Start d) :
    ∃ Q : ℝ, ∀ {P : Plane} {n i}, Signed P.angle n → High Q P.angle n →
      i+d ≤ n → P.rad i (i+d) n ≤ 8 / P.q (i+d) := by
  obtain ⟨Q,_,_,hp⟩ := hs
  refine ⟨Q,?_⟩
  intro P n i hu hq hi
  obtain ⟨hs',hh⟩ := P.word hu hq (show i ≤ n by omega)
  have he := (hp (P.drop i).main (fun j hj => hs' _ (by omega))
    (fun j hj => hh _ (by omega)) (P.drop i).sectors (n-i) (by omega)).1
  unfold Plane.rad
  rw [Nat.add_sub_cancel_left]
  rw [P.angle_drop] at he
  exact he.le

def AtDepth (A : System) (d : ℕ) :=
  ∀ {P : Plane} {n i}, Valid A P n → i+d ≤ n →
    P.rad i (i+d) n ≤ 8 / P.q (i+d)

theorem at_depth (hs : Start d) (Q C B : ℝ) :
    ∃ A : System, Q ≤ A.Q ∧ C ≤ A.C ∧ B ≤ A.B ∧ AtDepth A d := by
  obtain ⟨q,hq⟩ := starts hs
  obtain ⟨A,he,hc,hb⟩ := systems (max Q q) C B
  refine ⟨A,(le_max_left ..).trans he,hc,hb,?_⟩
  intro P n i h hi
  exact hq h.1 (fun j hj => ((le_max_right ..).trans he).trans_lt (h.2 j hj)) hi

/-- At each step the same comparison price works at two different
marks. The two comparisons may choose different lifts and parameters. -/
def Pairs (P : Plane) (A : System) (n : ℕ) (a : ℕ → ℕ) (m N : ℕ) (w : ℕ → ℝ) :=
  ∀ l < m, 1 ≤ w l ∧
    ∀ j, a (l+1)+3 ≤ j → j ≤ N →
      Match P (a l) (a (l+1)) j n A.C (w l) ∧
      Match P (a l) (a (l+1)) (j-1) n A.C (w l) ∧
      w l / (P.q (j-1) * P.q j) ≤ A.δ

theorem rules_of_pairs (h : Valid A P n) (hp : Partition a m N) (hn : N ≤ n)
    (hs : P.rad (a m) N n ≤ A.B/P.q N)
    (g : Pairs P A n a m N D) :
    Rules P.q (fun l => (margin A.C A.t)⁻¹ * D l) A.B a m N (U P n) := by
  have hb : 0 < A.B := by linarith [A.base]
  refine ⟨(u_bound P _ hn hb).mpr hs,?_,?_,?_⟩
  · intro l hl
    exact mul_nonneg (inv_nonneg.mpr (margin_control A.one A.small A.cap).1.le)
      (zero_le_one.trans (g l hl).1)
  · intro l hl j hj hj'
    exact h.stay (hp.step l hl) (by omega) (hj'.trans hn) (g l hl).1 ((g l hl).2 j hj hj').1
  · intro l hl j hj hj' hu
    obtain ⟨_,hg,ht⟩ := (g l hl).2 j hj hj'
    have hr := (u_bound P _ (hj'.trans hn) (by positivity : 0 < 2*A.B)).mp hu
    apply (u_bound P _ (by omega : j-1 ≤ n) hb).mpr
    apply h.reset (hp.step l hl) (by omega) (by omega) (g l hl).1 hg
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]

end LeanLibrary.TransferLoss
