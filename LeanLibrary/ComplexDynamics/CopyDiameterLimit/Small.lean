module

public import LeanLibrary.ComplexDynamics.CopyDiameterLimit.Mean

/-! CopyDiameterLimit — Small. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CopyDiameterLimit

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

open LeanLibrary.LastBlockJump

open LeanLibrary.UniformCopyRate

open LeanLibrary.RelativeAccuracy

variable {M : ℝ}

def LocalSmall (q : ℕ → ℝ) (L ρ : ℝ) :=
  Tendsto (fun n => (height q (n+1) + delta q L ρ n) / mass q (n+1)) atTop (𝓝 0)

theorem height_succ (hq : ∀ i, 1 ≤ q i) (n : ℕ) : height q n ≤ height q (n+1) := by
  cases n with
  | zero => simpa [height] using height_one hq 1
  | succ n =>
    rw [height,dite_eq_left (by omega)]
    apply le_sub_iff_add_le'.mp
    apply Finset.sup'_le
    intro i hi
    exact log_le_height (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))

theorem square_suffices (hq : ∀ i, 4 ≤ q i) (hL : 0 ≤ L) (hr : ρ ≤ 1)
    (h : Tendsto (fun n => height q (n+1)^2/mass q (n+1)) atTop (𝓝 0)) :
    LocalSmall q L ρ := by
  have h1 (i) : 1 ≤ q i := by linarith [hq i]
  have he := h.const_mul (1+2*L)
  rw [mul_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
  · intro n
    exact div_nonneg (add_nonneg (zero_le_one.trans (height_one h1 _)) (delta_nonneg h1 _ _ _))
      (mass_pos hq n).le
  intro n
  dsimp only
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (mass_pos hq _).le
  have hp := height_one h1 (n+1)
  have hh := pow_le_pow_left₀ (zero_le_one.trans (height_one h1 n)) (height_succ h1 n) 2
  have hd := (delta_height h1 hL hr n).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))
  nlinarith

theorem remainder_small (hq : ∀ i, 4 ≤ q i) (hg : Tendsto (meanLog q) atTop atTop)
    (h : LocalSmall q L ρ) :
    Tendsto (fun n => remainder q L ρ n / mass q (n+1)) atTop (𝓝 0) := by
  have h1 (i) : 1 ≤ q i := by linarith [hq i]
  unfold LocalSmall at h
  have he := (h.const_mul 2).add (entropy_small hq hg)
  rw [mul_zero,zero_add] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
  · intro n
    exact div_nonneg (zero_le_one.trans (remainder_one h1 _ _ _)) (mass_pos hq n).le
  intro n
  dsimp only
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (mass_pos hq _).le
  unfold remainder
  linarith [height_succ h1 n, log_le_height (q := q) (Nat.lt_succ_self n),
    delta_nonneg h1 L ρ n]

end LeanLibrary.CopyDiameterLimit
