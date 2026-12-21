module

public import LeanLibrary.ComplexDynamics.LastBlockJump.Jump

/-! LastBlockJump — Result. -/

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

/-- The matching consequence of Part I on all intervening blocks.
The mark is always strictly before the last index. -/
def Blocks (A : System) (P : Plane) (n : ℕ) :=
  ∀ {i b j}, i < b → b < j → j < n → Match P i b j n A.C (weight P i b)

theorem blocks (g : Across Q C) (hc : C ≤ A.C) (h : Valid A P n)
    (hq : High Q P.angle n) : Blocks A P n := by
  intro i b j hi hb hj
  exact (g h.1 hq hi hb hj).matching hi (by omega) hc

/-- Only one comparison is used, at the preceding repelling mark.
The last mark may be neutral. No use of (A) or (B). -/
theorem long_block (h : Valid A P n) (e : Estimates P.sectors n s A.R A.E A.t)
    (hq : High (32/A.R) P.angle n) (g : Blocks A P n) (hs : AtDepth A d)
    (hd : 2 ≤ d) (hn : d < n)
    (hg : factor A * (chainPeriod P.angle n:ℝ)^2 ≤ P.q n) :
    diam (levelLocus P.sectors n) ≤ multiplier A / P.q n := by
  cases n with
  | zero => omega
  | succ j =>
    let b := j+1-d
    have hi : 0 < b := by unfold b; omega
    have hb : b < j := by unfold b; omega
    have he : b+d = j+1 := by unfold b; omega
    have hp := hs h (show b+d ≤ j+1 by omega)
    rw [he] at hp
    have hw := weight_ge P hi.le
    have hc := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hw)
      (weight_period P (show b < j+1 by omega)) 2) (zero_le_one.trans (factor_one A))).trans hg
    apply (jump h e hi hb hw (g hi hb (by omega)) hp hc).trans
    have h1 := e.positive j (by omega) (by omega)
    have h2 : s j ≤ 35 := by
      apply (Real.log_le_log_iff h1 (by norm_num : (0:ℝ) < 35)).mp
      exact (scale_upper h hq e (show 0 < j by omega) (by omega)).trans
        (sub_le_self _ (mass_nonneg P.q_one j))
    have h3 := overhead_pos A
    have ha := P.q_pos (j+1)
    have hh := div_le_self h3.le (one_le_pow₀ (P.q_one j) : 1 ≤ P.q j ^ 2)
    calc
      _ ≤ 136*35*(overhead A.C * (72/P.q (j+1))) := by gcongr
      _ = _ := by unfold multiplier; ring

theorem long_log (h : Valid A P n) (e : Estimates P.sectors n s A.R A.E A.t)
    (hq : High (32/A.R) P.angle n) (g : Blocks A P n) (hs : AtDepth A d)
    (hd : 2 ≤ d) (hn : d < n)
    (hg : factor A * (chainPeriod P.angle n:ℝ)^2 ≤ P.q n) :
    Real.log (diam (levelLocus P.sectors n)) ≤
      Real.log (multiplier A) - (2/3)*mass P.q (n+1) := by
  have he := Real.log_le_log (diam_pos e le_rfl) (long_block h e hq g hs hd hn hg)
  rw [Real.log_div (multiplier_pos A).ne' (P.q_pos _).ne'] at he
  have hp := period_pos P n
  have hf := zero_lt_one.trans_le (factor_one A)
  have hl := Real.log_le_log (by positivity) hg
  rw [Real.log_mul hf.ne' (by positivity),Real.log_pow,period_log] at hl
  norm_num only [Nat.cast_ofNat] at hl
  rw [mass_succ]
  linarith [Real.log_nonneg (factor_one A)]

end LeanLibrary.LastBlockJump
