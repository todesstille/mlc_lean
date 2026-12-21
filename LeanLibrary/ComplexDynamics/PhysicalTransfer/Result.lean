module

public import LeanLibrary.ComplexDynamics.PhysicalTransfer.Matching

/-! PhysicalTransfer — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalTransfer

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

variable {A : System}

/-- Lowering the absolute mark by one. The final child may be neutral.
All the hypotheses on the price depend only on the two local denominators. -/
theorem Valid.reset (h : Valid A P n) (hi : i < b) (hb : b < j) (hn : j+1 ≤ n)
    (hw : 1 ≤ w) (g : Match P i b j n A.C w)
    (hr : P.rad b (j+1) n ≤ 2*A.B/P.q (j+1))
    (ht : w/(P.q j*P.q (j+1)) ≤ A.δ) :
    P.rad i j n ≤ A.B/P.q j := by
  have hj : j ≤ n := by omega
  have hs := h.small hn
  exact (h.read (hi.trans hb) hj).reset A.one A.small A.cap hw (P.q_one j) (h.amp hj)
    (unit_turn (h.1 j hj)).2 A.scale (P.q_pos _) hs (P.rad_pos b hn).le hr ht
    (h.parent hb.le hn (hr.trans hs) g)

/-- The sharper version in §8, with both branches of the minimum. -/
theorem Valid.centered (h : Valid A P n) (hi : i < b) (hb : b < j) (hn : j+1 ≤ n)
    (hw : 1 ≤ w) (g : Match P i b j n A.C w)
    (hr : P.rad b (j+1) n ≤ A.t)
    (ht : w*P.rad b (j+1) n/P.q j ≤ margin A.C A.t) :
    let r := P.rad b (j+1) n
    let Z := P.q j
    P.rad i j n ≤ amplitude A.C/Z ∧
    ∀ x ∈ P.X i n, ‖log (P.mark i j x) - turnLog (P.angle j)‖ ≤
      overhead A.C / Z^2 * (r + min (w^2*r^2) (w*r)) ∧
      (log (P.mark i j x)).re ≤ overhead A.C * min (1/Z^2) (w^2*r^2/Z^2) := by
  have hj : j ≤ n := by omega
  exact (h.read (hi.trans hb) hj).lower_mark A.one A.small A.cap hw (P.q_one j)
    (h.amp hj) (unit_turn (h.1 j hj)).2 (P.rad_pos b hn).le hr ht (h.parent hb.le hn hr g)

/-- Once the bound at any nonzero period index has been obtained, both
the location and the diameter use the same physical scale. -/
theorem Valid.localize {s : ℕ → ℝ} (h : Valid A P n)
    (e : Estimates P.sectors n s A.R A.E A.t)
    (hn : j+1 ≤ n) (hr : P.rad 0 (j+1) n ≤ 2*A.B/P.q (j+1)) :
    P.X 0 n ⊆ closedBall (P.root j) (68*s (j+1)*(2*A.B/P.q (j+1))) ∧
    diam (P.X 0 n) ≤ 136*s (j+1)*(2*A.B/P.q (j+1)) :=
  e.upper P.main hn le_rfl (hr.trans (h.small hn)) hr

end LeanLibrary.PhysicalTransfer
