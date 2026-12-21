module

public import LeanLibrary.ComplexDynamics.TerminalReciprocals.Inverse

/-! TerminalReciprocals — Entry. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalReciprocals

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

def allowance (C t : ℝ) := t/(4*(price C+4))

theorem allowance_pos (hc : 1 ≤ C) (ht : 0 < t) : 0 < allowance C t := by
  have hh := price_ge hc
  unfold allowance
  positivity

theorem allowance_le (hc : 1 ≤ C) (ht : 0 < t) : allowance C t ≤ t := by
  unfold allowance
  exact div_le_self ht.le (by linarith [price_ge hc])

theorem scaled_size (a M : ℂ) (hz : 0 < Z) :
    ‖scaled a M Z‖ = Z^2*‖M-a‖ := by
  rw [scaled,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hz.le,norm_sub_rev]

/-- Initial entry on the physical side uses only the crude bound at the
right parent, so there is no preceding smallness hypothesis on the left. -/
theorem enter (h : Pair L M D) (hc : 1 ≤ C) (hw : 1 ≤ w) (hd : D ≤ C*w^2)
    (hz : 8 ≤ Z) (ha : ‖a‖ ≤ 7/Z) (ht : 0 < t) (ht' : t ≤ 1)
    (hy : M.re ≤ C*(‖y‖/Z)^2) (hm : ‖M-a‖ ≤ 4*‖y‖/Z^2)
    (hs : w*‖y‖ ≤ allowance C t) :
    ‖L‖ ≤ 1 ∧ ‖scaled a L Z‖ < t/2 := by
  have hp := price_ge hc
  have hZ : 0 < Z := by linarith
  have h1 := (h.coarse hc hw hd hy).1
  have h2 := le_mul_of_one_le_left (norm_nonneg y) hw
  have h3 := (hs.trans (allowance_le hc ht)).trans ht'
  have h4 : 0 ≤ w*‖y‖ := by positivity
  have h5 : price C*(w*‖y‖)^2 ≤ price C*(w*‖y‖) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have he : ‖scaled a L Z - scaled a M Z‖ ≤ price C * (w*‖y‖)^2 := by
    rw [scaled_distance _ _ _ hZ]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by field_simp)
  have hh : ‖scaled a M Z‖ ≤ 4*‖y‖ := by
    rw [scaled_size _ _ hZ,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hm
  have hg : ‖scaled a L Z‖ < t/2 := by
    have hu := (le_div_iff₀ (by linarith : 0 < 4*(price C+4))).mp hs
    linarith [norm_le_norm_sub_add (scaled a L Z) (scaled a M Z)]
  refine ⟨?_,hg⟩
  rw [scaled_size _ _ hZ] at hg
  have hl : ‖L-a‖ ≤ 1/Z := by
    rw [le_div_iff₀ hZ]
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : Z ≤ Z^2) (norm_nonneg (L-a))]
  linarith [norm_le_norm_sub_add L a,(show 1/Z+7/Z ≤ 1 by rw [← add_div,div_le_iff₀ hZ]; linarith)]

end LeanLibrary.TerminalReciprocals
