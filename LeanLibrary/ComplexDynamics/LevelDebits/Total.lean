module

public import LeanLibrary.ComplexDynamics.LevelDebits.Distant

/-! LevelDebits — Total. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LevelDebits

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

theorem log_four {x : ℝ} (h : 4 ≤ x) : 1 ≤ Real.log x := by
  have he := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at he
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<2*2) (by linarith : 2*2 ≤ x)
  rw [Real.log_mul (by norm_num) (by norm_num)] at hh
  linarith

theorem ell_bound (h1 : 4 ≤ q i) (h2 : 4 ≤ q (i+1)) :
    ell q i ≤ 2*(Real.log (q i) + Real.log (q (i+1))) := by
  have hp : 0 < q i := by linarith
  have hg : 0 < q (i+1) := by linarith
  have hh := Real.log_le_log (show 0 < q i + q (i+1) by positivity)
    (show q i + q (i+1) ≤ q i * q (i+1) by nlinarith)
  rw [Real.log_mul hp.ne' hg.ne'] at hh
  unfold ell pairSum
  linarith [log_four h1,log_four h2]

theorem ell_total (hq : ∀ i, 1 ≤ q i) (hh : ∀ i < n, 4 ≤ q i) :
    ∑ i ∈ Finset.range (n-1), ell q i ≤ 4*mass q n := by
  cases n with
  | zero => simp [mass]
  | succ n =>
    rw [Nat.add_sub_cancel]
    have he := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
      ell_bound (q := q) (i := i) (hh i (by have := Finset.mem_range.mp hi; omega))
        (hh (i+1) (by have := Finset.mem_range.mp hi; omega)))
    have ht := Finset.sum_range_sub (fun i => Real.log (q i)) n
    rw [Finset.sum_sub_distrib] at ht
    rw [← Finset.mul_sum,Finset.sum_add_distrib] at he
    rw [mass,Finset.sum_range_succ]
    linarith [Real.log_nonneg (hq n),Real.log_nonneg (hq 0)]

theorem Far.total (g : Far q y n d K) (s : Shape q κ y n) (hk : 0 ≤ K) (hp : 0 < κ)
    (hq : ∀ i, 1 ≤ q i) (hh : ∀ i < n, 4 ≤ q i) (hd : 1 ≤ d) (u : ℕ) :
    ∑ j ∈ Finset.Ico u n, farDebit q y d K κ j ≤ (8*K/κ)*mass q n := by
  rw [exchange]
  have he := Finset.sum_le_sum (s := Finset.range (n-1))
    (fun i _ => g.column_sum s hk hq hd u i)
  rw [← Finset.mul_sum] at he
  exact (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (ell_total hq hh) hk)) (by positivity : 0 ≤ 2/κ)).trans_eq (by ring)

end LeanLibrary.LevelDebits
