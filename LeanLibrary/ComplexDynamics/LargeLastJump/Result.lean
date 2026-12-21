module

public import LeanLibrary.ComplexDynamics.LargeLastJump.Jump

/-! LargeLastJump — Result. -/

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

theorem price_log (P : Plane) (i : ℕ) :
    Real.log (priceOne P i) = Real.log (P.q i)/2 + Real.log (P.q (i+1)) := by
  rw [priceOne,Real.log_mul (Real.sqrt_pos.mpr (P.q_pos _)).ne' (P.q_pos _).ne',
    Real.log_sqrt (P.q_pos _).le]

theorem total_log {H : ℝ} (hb : b ≤ n) (hp : 0 ≤ H)
    (hu : ∀ i ≤ b, Real.log (P.q i) ≤ H) :
    Real.log (W P b) ≤ Real.log ((n:ℝ)+1) + 3/2*H := by
  have he (i) (hi : i ∈ Finset.range b) : priceOne P i ≤ Real.exp (3/2*H) := by
    have hh := Finset.mem_range.mp hi
    rw [← Real.log_le_iff_le_exp (zero_lt_one.trans_le (price_one P i)),price_log]
    linarith [hu i hh.le,hu (i+1) hh]
  have hg := Finset.sum_le_card_nsmul _ _ _ he
  rw [nsmul_eq_mul] at hg
  have ha := mul_le_mul_of_nonneg_right (by exact_mod_cast hb : (b:ℝ) ≤ n)
    (Real.exp_pos (3/2*H)).le
  have hl := Real.add_one_le_exp (3/2*H)
  rw [Finset.card_range] at hg
  rw [Real.log_le_iff_le_exp (zero_lt_one.trans_le (W_one P b)),Real.exp_add,
    Real.exp_log (by positivity)]
  unfold W total
  linarith

theorem total_height (P : Plane) (hb : b < n) :
    Real.log (W P b) ≤ Real.log ((n:ℝ)+1) + 3/2*height P.q n := by
  apply total_log hb.le (zero_le_one.trans (height_one P.q_one n))
  intro i hi
  linarith [log_le_height (q := P.q) (hi.trans_lt hb)]

theorem total_bounded (P : Plane) (hb : b ≤ n) (hD : 1 ≤ D)
    (h : ∀ i ≤ b, P.q i ≤ D*P.q b) :
    Real.log (W P b) ≤ Real.log ((n:ℝ)+1) + 3/2*(Real.log D + Real.log (P.q b)) := by
  apply total_log hb (add_nonneg (Real.log_nonneg hD) (Real.log_nonneg (P.q_one _)))
  intro i hi
  rw [← Real.log_mul (zero_lt_one.trans_le hD).ne' (P.q_pos _).ne']
  exact Real.log_le_log (P.q_pos _) (h _ hi)

end LeanLibrary.LargeLastJump
