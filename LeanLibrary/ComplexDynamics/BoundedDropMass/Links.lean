module

public import LeanLibrary.ComplexDynamics.LastJumpAccuracy.Result

/-! Part II, §§4 and A. Mass of the unpaid tail under bounded drops. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BoundedDropMass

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
variable {L M G Z D μ ρ κ T K α : ℝ} {l : ℕ}

open LeanLibrary.TerminalReciprocals

open LeanLibrary.TerminalTransfer

variable {p₀ : ℕ → ℕ} {v : ℕ → ℝ} {m : ℕ} {s : ℕ → ℝ}

open LeanLibrary.TerminalPath

open LeanLibrary.DropCover LeanLibrary.CopyLogScale

open LeanLibrary.LargeLastJump

open LeanLibrary.LevelDebits LeanLibrary.DropPredecessors LeanLibrary.RelativeAccuracy
open LeanLibrary.UniformCopyRate LeanLibrary.CopyDiameterLimit LeanLibrary.LastBlockJump
variable {q : ℕ → ℝ}

open LeanLibrary.LastJumpAccuracy

open LeanLibrary.DropMass
variable {f : ℕ → ℝ} {u : ℕ}

/-- D bounds every earlier denominator in terms of every later one
through the first n positions, with no bound on upward jumps. -/
def Drops (q : ℕ → ℝ) (D : ℝ) (n : ℕ) :=
  ∀ i j, i ≤ j → j < n → q i ≤ D*q j

def cap (D ρ : ℝ) := Real.exp (ρ * Real.log D / (1-ρ))

theorem link_cap (h : Drops q D n) (hd : 1 ≤ D) (hq : ∀ i, 1 ≤ q i)
    (hp : 0 ≤ ρ) (hr : ρ < 1) (hj : j < n) (g : Link q L ρ i j) :
    q j ≤ cap D ρ := by
  have hh := Real.log_le_log (zero_lt_one.trans_le (hq j)) g.power
  rw [Real.log_rpow (zero_lt_one.trans_le (hq i))] at hh
  have hl := Real.log_le_log (zero_lt_one.trans_le (hq i)) (h i j g.prior.le hj)
  rw [Real.log_mul (zero_lt_one.trans_le hd).ne' (zero_lt_one.trans_le (hq j)).ne'] at hl
  rw [cap,← Real.log_le_iff_le_exp (zero_lt_one.trans_le (hq j)),
    le_div_iff₀ (by linarith : 0 < 1-ρ)]
  linarith [mul_le_mul_of_nonneg_left hl hp]

theorem log_square {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4*x := by
  have hp := zero_lt_one.trans_le hx
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at hh
  have hs := pow_le_pow_left₀ (Real.log_nonneg hx)
    (show Real.log x ≤ 2*Real.sqrt x by linarith) 2
  rw [mul_pow,Real.sq_sqrt hp.le] at hs
  linarith

theorem prefix_times (h : Drops q D n) (hd : 1 ≤ D) (hq : ∀ i, 1 ≤ q i)
    (hu : u ≤ j) (hn : j < n) :
    mass q u * Real.log (q j) ≤ (n:ℝ)*((Real.log D+4)*q j) := by
  have hh (i : ℕ) (hi : i ∈ Finset.range u) :
      Real.log (q i) * Real.log (q j) ≤ (Real.log D+4)*q j := by
    have hg := Real.log_le_log (zero_lt_one.trans_le (hq i))
      (h i j ((Finset.mem_range.mp hi).le.trans hu) hn)
    rw [Real.log_mul (zero_lt_one.trans_le hd).ne' (zero_lt_one.trans_le (hq j)).ne'] at hg
    have ht := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (hq j))
    apply (mul_le_mul_of_nonneg_right hg (Real.log_nonneg (hq j))).trans
    linarith [log_square (hq j),mul_le_mul_of_nonneg_left
      (show Real.log (q j) ≤ q j by linarith) (Real.log_nonneg hd)]
  have he := Finset.sum_le_card_nsmul _ _ _ hh
  rw [← Finset.sum_mul,nsmul_eq_mul,Finset.card_range] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hu.trans hn.le)
    (mul_nonneg (add_nonneg (Real.log_nonneg hd) (by norm_num)) (zero_le_one.trans (hq _))))

end LeanLibrary.BoundedDropMass
