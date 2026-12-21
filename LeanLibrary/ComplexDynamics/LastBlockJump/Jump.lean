module

public import LeanLibrary.ComplexDynamics.LastBlockJump.Center

/-! LastBlockJump — Jump. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LastBlockJump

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

open LeanLibrary.TransferLoss

variable {T κ K : ℝ} {q : ℕ → ℝ} {v y : ℕ → ℕ → ℝ} {l m N : ℕ}

open LeanLibrary.TruncatedMarks

variable {u : ℕ} {α : ℝ}

open LeanLibrary.LevelDebits

variable {f : ℕ → ℝ} {D c ρ L : ℝ} {F : Finset ℕ}

open LeanLibrary.DropPredecessors

open scoped Classical

open LeanLibrary.DropCover

open LeanLibrary.DropMass

variable {s : ℕ → ℝ} {a : ℝ}

open LeanLibrary.CopyLogScale

def factor (A : System) := max 1 (8 / margin A.C A.t)

theorem factor_one (A : System) : 1 ≤ factor A := le_max_left ..

theorem jump_cost {r z x : ℝ} (hz : 1 ≤ z) (hx : 0 < x)
    (hw : 1 ≤ w) (hr : 0 ≤ r) (hs : r ≤ 8/x) (hg : factor A * w^2 ≤ x) :
    w*r/z ≤ margin A.C A.t ∧ r + min (w^2*r^2) (w*r) ≤ 72/x := by
  have hp := (margin_control A.one A.small A.cap).1
  have hh : w^2*r ≤ margin A.C A.t := by
    have he := (mul_le_mul_of_nonneg_right
      (show 8 / margin A.C A.t ≤ factor A from le_max_right ..) (sq_nonneg w)).trans hg
    rw [div_mul_eq_mul_div,div_le_iff₀ hp] at he
    apply (mul_le_mul_of_nonneg_left hs (sq_nonneg w)).trans
    rw [← mul_div_assoc,div_le_iff₀ hx]
    linarith
  have h8 : w^2*r ≤ 8 := hh.trans ((margin_control A.one A.small A.cap).2.1.trans
    (by linarith [A.cap]))
  constructor
  · exact (div_le_self (mul_nonneg (zero_le_one.trans hw) hr) hz).trans
      ((mul_le_mul_of_nonneg_right (by nlinarith : w ≤ w^2) hr).trans hh)
  have he := mul_le_mul_of_nonneg_right h8 hr
  have hg' := min_le_left (w^2*r^2) (w*r)
  rw [show (72:ℝ)/x = 9*(8/x) by ring]
  linarith

theorem jump (h : Valid A P (j+1)) (e : Estimates P.sectors (j+1) s A.R A.E A.t)
    (hi : 0 < b) (hb : b < j) (hw : 1 ≤ w) (g : Match P 0 b j (j+1) A.C w)
    (hs : P.rad b (j+1) (j+1) ≤ 8/P.q (j+1))
    (hg : factor A * w^2 ≤ P.q (j+1)) :
    diam (levelLocus P.sectors (j+1)) ≤ 136*s j *
      (overhead A.C / (P.q j)^2 * (72/P.q (j+1))) := by
  obtain ⟨ht,hl⟩ := jump_cost (P.q_one j) (P.q_pos _) hw (P.rad_pos b le_rfl).le hs hg
  have hr := hs.trans ((div_le_div_of_nonneg_right
    (show (8:ℝ) ≤ 2*A.B by linarith [A.base]) (P.q_pos _).le).trans (h.small le_rfl))
  have hp := overhead_pos A
  have he := e.positive j (by omega) (by omega)
  exact (center_bound h e hi hb le_rfl hw g hr ht).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity))

def multiplier (A : System) := 136 * 35 * overhead A.C * 72

theorem multiplier_pos (A : System) : 0 < multiplier A := by
  have := overhead_pos A
  unfold multiplier
  positivity

end LeanLibrary.LastBlockJump
