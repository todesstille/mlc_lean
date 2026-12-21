module

public import LeanLibrary.ComplexDynamics.TerminalPath.Walk

/-! TerminalPath — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalPath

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

theorem final_scale (e : Estimates P.sectors n s A.R A.E A.t) (hn : 0 < n) :
    s n / (P.q n)^2 ≤ 17 * s (n+1) := by
  have hh : 1/17 ≤ s (n+1) * (P.q n)^2 / s n := (e.ratio n hn le_rfl).1
  rw [le_div_iff₀ (e.positive n hn (by omega))] at hh
  rw [div_le_iff₀ (pow_pos (P.q_pos n) 2)]
  linarith

theorem final_diameter (hv : Valid A P n) (e : Estimates P.sectors n s A.R A.E A.t)
    (hn : 0 < n) (hr : Rlast P 0 n ≤ 16/P.q n) (h : Centered P 0 n B) (hb : 0 ≤ B) :
    P.X 0 n ⊆ closedBall (P.root n) (68*17*B*s (n+1)) ∧
    diam (P.X 0 n) ≤ 136*17*B*s (n+1) := by
  have ht := hr.trans ((div_le_div_of_nonneg_right
    (show (16:ℝ) ≤ 2*A.B by linarith [A.base]) (P.q_pos _).le).trans (hv.small le_rfl))
  have hs := e.positive n hn (by omega)
  have he := final_scale e hn
  have hp := e.positive (n+1) (by omega) le_rfl
  have hh : P.X 0 n ⊆ closedBall (P.root n) (68*17*B*s (n+1)) := by
    intro x hx
    apply mem_closedBall.mpr
    cases n with
    | zero => omega
    | succ j =>
      apply (e.locate j (j+1) le_rfl le_rfl ht x hx).2.trans
      apply (mul_le_mul_of_nonneg_left (h x hx) (by positivity : 0 ≤ 68*s (j+1))).trans
      have ha := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 68*B)
      convert ha using 1 <;> ring
  exact ⟨hh,(diam_mono hh isBounded_closedBall).trans
    ((diam_closedBall (by positivity)).trans_eq (by ring))⟩

/-- A bound for the cost of the whole path, regardless of its length. -/
theorem Path.diameter (h : Path A P n m p₀ v) (hc : 0 < C) (hd : 0 < δ)
    (ht : Transfers A Q δ C) (hv : Valid A P n) (hq : High Q P.angle n)
    (e : Estimates P.sectors n s A.R A.E A.t)
    (hg : hurdle C δ * total v m ≤ P.q n) (hs : Rlast P (p₀ m) n ≤ 8/P.q n)
    (hb : 0 < B) (ha : Centered P (p₀ m) n B) :
    diam (P.X 0 n) ≤ 136*17*(128*C+B) * total v m * s (n+1) := by
  obtain ⟨hr,hh⟩ := h.finish hc hd ht hv hq hg hs hb ha
  have hn := h.end_index
  have hw := h.one
  exact (final_diameter hv e (by omega) hr hh (by positivity)).2.trans_eq (by ring)

end LeanLibrary.TerminalPath
