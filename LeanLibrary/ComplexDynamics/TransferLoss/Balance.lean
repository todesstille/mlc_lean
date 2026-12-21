module

public import LeanLibrary.ComplexDynamics.SatelliteShrinking.Result

/-! Part I, §8.3. Paid losses on an arbitrary partition of the initial block. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransferLoss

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

open LeanLibrary.SatelliteShrinking

variable {q D : ℕ → ℝ} {a : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {m N : ℕ}

/-- Costs already paid, plus the unrecovered portion of the current
mark. The positive part is essential if a stay improves the mark. -/
def balance (q : ℕ → ℝ) (B : ℝ) (N j : ℕ) (v : ℝ) :=
  (∑ l ∈ Finset.Ico (j+1) (N+1), q l) + max 0 (2*q j - 2*B*v)

theorem stay_bound (hb : 0 ≤ B) {v w c : ℝ} (hc : 0 ≤ c) (h : v-c ≤ w) :
    balance q B N j w ≤ balance q B N j v + 2*B*c := by
  unfold balance
  rw [add_assoc]
  apply add_le_add le_rfl
  apply max_le
  · exact add_nonneg (le_max_left ..) (by positivity)
  have he := mul_le_mul_of_nonneg_left h hb
  linarith [le_max_right (0:ℝ) (2*q j - 2*B*v)]

theorem drop_bound (hb : 0 < B) {v w z c : ℝ} (hj : j ≤ N) (hp : 0 < j)
    (h : v-c ≤ w) (hf : w < q j/(2*B)) (hg : q (j-1)/B ≤ z) :
    balance q B N (j-1) z ≤ balance q B N j v + 2*B*c := by
  have he : 2*q (j-1)-2*B*z ≤ 0 := by linarith [(div_le_iff₀ hb).mp hg]
  have hl := (lt_div_iff₀ (by positivity : 0 < 2*B)).mp hf
  unfold balance
  rw [Nat.sub_add_cancel hp,max_eq_left he,add_zero,Finset.sum_Ico_eq_sub _ (by omega),
    Finset.sum_Ico_eq_sub _ (by omega),Finset.sum_range_succ q j]
  linarith [le_max_right (0:ℝ) (2*q j - 2*B*v),mul_le_mul_of_nonneg_left h hb.le]

structure Partition (a : ℕ → ℕ) (m N : ℕ) : Prop where
  start : a 0 = 0
  step : ∀ l < m, a l < a (l+1)
  last : a m + 3 ≤ N

structure Rules (q D : ℕ → ℝ) (B : ℝ) (a : ℕ → ℕ) (m N : ℕ) (u : ℕ → ℕ → ℝ) : Prop where
  base : q N/B ≤ u (a m) N
  cost : ∀ l < m, 0 ≤ D l
  stay : ∀ l < m, ∀ j, a (l+1)+3 ≤ j → j ≤ N → u (a (l+1)) j - D l ≤ u (a l) j
  reset : ∀ l < m, ∀ j, a (l+1)+3 ≤ j → j ≤ N →
    q j/(2*B) ≤ u (a (l+1)) j → q (j-1)/B ≤ u (a l) (j-1)

end LeanLibrary.TransferLoss
