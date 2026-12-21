module

public import LeanLibrary.ComplexDynamics.TransferLoss.Result

/-! Part II, §2.4. Ordered rows of truncated inverse radii. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TruncatedMarks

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

variable {T κ K : ℝ} {q : ℕ → ℝ} {u y : ℕ → ℕ → ℝ} {l m N : ℕ}

/-- j is the absolute period index. The cap uses the denominator with
zero-based index j, the next angle. -/
def entry (q : ℕ → ℝ) (T κ : ℝ) (u : ℕ → ℕ → ℝ) (i j : ℕ) :=
  min (κ*q j) (max 0 (u i j-T))

def loss (y : ℕ → ℕ → ℝ) (b j : ℕ) := max 0 (y b j - y (b-1) j)

theorem entry_loss {c : ℝ} (hc : 0 ≤ c) (h : u b j - c ≤ u (b-1) j) :
    loss (entry q T κ u) b j ≤ c := by
  apply max_le hc
  rw [sub_le_iff_le_add,entry,entry,add_min]
  apply le_min
  · exact (min_le_left ..).trans (le_add_of_nonneg_left hc)
  apply (min_le_right ..).trans
  apply max_le
  · exact add_nonneg hc (le_max_left ..)
  linarith [le_max_right (0:ℝ) (u (b-1) j-T)]

/-- A positive entry forces every admissible earlier entry to be full. -/
structure Shape (q : ℕ → ℝ) (κ : ℝ) (y : ℕ → ℕ → ℝ) (n : ℕ) : Prop where
  range : ∀ i j, 0 ≤ y i j ∧ y i j ≤ κ*q j
  earlier : ∀ i m j, i < m → m < j → j ≤ n → 0 < y i j → y i m = κ*q m

theorem Shape.le_of_lt (s : Shape q κ y n) (hi : i < j) (_hb : b < j) (hj : j ≤ n)
    (h : y i j < y b j) (_hk : i < k) (hg : b < k) (hn : k ≤ n) : y i k ≤ y b k := by
  rcases lt_trichotomy k j with ha|rfl|ha
  · rw [s.earlier b k j hg ha hj ((s.range i j).1.trans_lt h)]
    exact (s.range i k).2
  · exact h.le
  · by_cases hp : 0 < y i k
    · rw [s.earlier i j k hi ha hn hp] at h
      exact False.elim (h.not_ge (s.range b j).2)
    exact (le_of_not_gt hp).trans (s.range b k).1

theorem Shape.order (s : Shape q κ y n) (i b : ℕ) :
    (∀ j, i < j → b < j → j ≤ n → y i j ≤ y b j) ∨
    (∀ j, i < j → b < j → j ≤ n → y b j ≤ y i j) := by
  by_cases h : ∀ j, i < j → b < j → j ≤ n → y i j ≤ y b j
  · exact Or.inl h
  push Not at h
  obtain ⟨j,hi,hb,hj,he⟩ := h
  exact Or.inr fun _ g k hn => s.le_of_lt hb hi hj he k g hn

/-- This works even for a noncontiguous subset of the common interval. -/
theorem Shape.loss_sum (s : Shape q κ y n) {F : Finset ℕ}
    (h : ∀ j ∈ F, b < j ∧ j ≤ n) :
    ∑ j ∈ F, loss y b j = max 0 (∑ j ∈ F, (y b j - y (b-1) j)) := by
  rcases s.order b (b-1) with hl|hr
  · have hh (j) (hj : j ∈ F) : y b j - y (b-1) j ≤ 0 :=
      sub_nonpos.mpr (hl j (h j hj).1 (by have := (h j hj).1; omega) (h j hj).2)
    rw [max_eq_left (Finset.sum_nonpos hh)]
    exact Finset.sum_eq_zero fun j hj => max_eq_left (hh j hj)
  · have hh (j) (hj : j ∈ F) : 0 ≤ y b j - y (b-1) j :=
      sub_nonneg.mpr (hr j (h j hj).1 (by have := (h j hj).1; omega) (h j hj).2)
    rw [max_eq_right (Finset.sum_nonneg hh)]
    exact Finset.sum_congr rfl fun j hj => max_eq_right (hh j hj)

end LeanLibrary.TruncatedMarks
