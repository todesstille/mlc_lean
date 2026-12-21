module

public import LeanLibrary.ComplexDynamics.DropPredecessors.Result

/-! Part II, §3.3. All positions explained by the prefix lie in one window. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DropCover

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

/-- The extra candidate at n always contributes the empty sum to Δ. -/
def window (q : ℕ → ℝ) (L ρ : ℝ) (k n : ℕ) :=
  (Finset.range n).filter fun j => Link q L ρ k j

def delta (q : ℕ → ℝ) (L ρ : ℝ) (n : ℕ) :=
  (Finset.range (n+1)).sup' ⟨n,Finset.mem_range.mpr (by omega)⟩
    fun k => ∑ j ∈ window q (2*L) ρ k n, Real.log (q j)

def height (q : ℕ → ℝ) (n : ℕ) :=
  1 + (if hn : 0 < n then
    (Finset.range n).sup' ⟨0,Finset.mem_range.mpr hn⟩ fun i => Real.log (q i)
    else 0)

theorem log_le_height (hi : i < n) : Real.log (q i) ≤ height q n - 1 := by
  rw [height,dite_eq_left (show 0 < n by omega),add_sub_cancel_left]
  exact Finset.le_sup' (fun j => Real.log (q j)) (Finset.mem_range.mpr hi)

theorem height_one (hq : ∀ i, 1 ≤ q i) (n : ℕ) : 1 ≤ height q n := by
  cases n with
  | zero => simp [height]
  | succ n => linarith [log_le_height (q := q) (Nat.zero_lt_succ n),Real.log_nonneg (hq 0)]

theorem height_mass (hq : ∀ i, 1 ≤ q i) (n : ℕ) : height q n ≤ 1 + mass q n := by
  rw [height]
  apply add_le_add le_rfl
  split
  · apply Finset.sup'_le
    intro i hi
    exact Finset.single_le_sum (f := fun j => Real.log (q j))
      (fun j _ => Real.log_nonneg (hq j)) hi
  exact Finset.sum_nonneg fun j _ => Real.log_nonneg (hq j)

theorem delta_nonneg (hq : ∀ i, 1 ≤ q i) (L ρ : ℝ) (n : ℕ) : 0 ≤ delta q L ρ n := by
  unfold delta
  exact (Finset.sum_nonneg fun j _ => Real.log_nonneg (hq j)).trans
    (Finset.le_sup' (fun k => ∑ j ∈ window q (2*L) ρ k n, Real.log (q j)) (Finset.mem_range.mpr (Nat.lt_succ_self n)))

theorem window_card (hq : ∀ i, 1 ≤ q i) (hL : 0 ≤ L) (ρ : ℝ) (k n : ℕ) :
    ((window q L ρ k n).card:ℝ) ≤ L*Real.log (q k) := by
  apply after_card (mul_nonneg hL (Real.log_nonneg (hq _)))
  intro j hj
  have he := (Finset.mem_filter.mp hj).2
  exact ⟨he.prior,he.window⟩

theorem window_sum (hq : ∀ i, 1 ≤ q i) (hL : 0 ≤ L) (hr : ρ ≤ 1) (k n : ℕ) :
    ∑ j ∈ window q L ρ k n, Real.log (q j) ≤ L*(Real.log (q k))^2 := by
  have he (j) (hj : j ∈ window q L ρ k n) : Real.log (q j) ≤ Real.log (q k) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (hq k) hr
    rw [Real.rpow_one] at hh
    exact Real.log_le_log (zero_lt_one.trans_le (hq j)) ((Finset.mem_filter.mp hj).2.power.trans hh)
  have hs := Finset.sum_le_card_nsmul _ _ _ he
  rw [nsmul_eq_mul] at hs
  exact (hs.trans (mul_le_mul_of_nonneg_right (window_card hq hL ρ k n)
    (Real.log_nonneg (hq k)))).trans_eq (by ring)

theorem delta_height (hq : ∀ i, 1 ≤ q i) (hL : 0 ≤ L) (hr : ρ ≤ 1) (n : ℕ) :
    delta q L ρ n ≤ 2*L*(height q n)^2 := by
  apply Finset.sup'_le
  intro k hk
  by_cases h : k < n
  · have hh := log_le_height (q := q) h
    exact (window_sum hq (by positivity : 0 ≤ 2*L) hr k n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (hq k)) (by linarith) 2)
        (by positivity))
  have he : window q (2*L) ρ k n = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hl,hh⟩ := Finset.mem_filter.mp hj
    exact h (hh.prior.trans (Finset.mem_range.mp hl))
  rw [he,Finset.sum_empty]
  positivity

end LeanLibrary.DropCover
