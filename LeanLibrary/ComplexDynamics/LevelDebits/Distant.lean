module

public import LeanLibrary.ComplexDynamics.LevelDebits.Split

/-! LevelDebits — Distant. -/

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

def column (q : ℕ → ℝ) (d : ℕ) (K : ℝ) (u n i : ℕ) :=
  (Finset.Ico u n).filter fun j => i ∈ farSet q d K j

theorem suffix (h : (column q d K u n i).Nonempty) :
    ∃ l < n, i+1+d ≤ l ∧ K*ell q i ≤ (l:ℝ) - (i+1:ℕ) ∧
      column q d K u n i = Finset.Ico l n := by
  let F := column q d K u n i
  let l := F.min' h
  have hh : l ∈ column q d K u n i := F.min'_mem h
  obtain ⟨hl,hh'⟩ := Finset.mem_filter.mp hh
  obtain ⟨hu,hn⟩ := Finset.mem_Ico.mp hl
  obtain ⟨he,hk⟩ := mem_far.mp hh'
  refine ⟨l,hn,he,hk,?_⟩
  ext j
  constructor
  · intro hj
    exact Finset.mem_Ico.mpr ⟨Finset.min'_le F j hj,
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2⟩
  intro hj
  obtain ⟨hj,hn⟩ := Finset.mem_Ico.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hu.trans hj,hn⟩,mem_far.mpr
    ⟨he.trans hj,hk.trans (sub_le_sub (by exact_mod_cast hj) le_rfl)⟩⟩

theorem Far.column_sum (g : Far q y n d K) (s : Shape q κ y n) (hk : 0 ≤ K)
    (hq : ∀ i, 1 ≤ q i) (hd : 1 ≤ d) (u i : ℕ) :
    ∑ j ∈ column q d K u n i, loss y (i+1) j ≤ K*ell q i := by
  have hp := mul_nonneg hk (ell_pos hq i).le
  by_cases h : (column q d K u n i).Nonempty
  · obtain ⟨l,hn,hl,he,hc⟩ := suffix h
    rw [hc,s.loss_sum]
    · exact max_le hp (g i l n hl hn le_rfl he)
    · intro j hj
      have := Finset.mem_Ico.mp hj
      omega
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
  exact hp

theorem exchange (q : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (d u n : ℕ) (K κ : ℝ) :
    (∑ j ∈ Finset.Ico u n, farDebit q y d K κ j) =
      2/κ * ∑ i ∈ Finset.range (n-1), ∑ j ∈ column q d K u n i, loss y (i+1) j := by
  simp only [farDebit,column,Finset.sum_filter]
  rw [← Finset.mul_sum,Finset.sum_comm (s := Finset.range (n-1))]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_filter]
  congr 1
  ext i
  rw [Finset.mem_filter,Finset.mem_range,mem_far]
  have := Finset.mem_Ico.mp hj
  constructor
  · intro h; exact ⟨by have := h.1; omega,h⟩
  · exact And.right

end LeanLibrary.LevelDebits
