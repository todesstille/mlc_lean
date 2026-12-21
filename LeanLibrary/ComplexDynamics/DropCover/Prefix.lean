module

public import LeanLibrary.ComplexDynamics.DropCover.Windows

/-! DropCover — Prefix. -/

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

/-- Include *every* position which has a link to the prefix, so no
choice of one predecessor per position needs to be fixed globally. -/
def explained (q : ℕ → ℝ) (L ρ : ℝ) (u n : ℕ) :=
  (Finset.Ico u n).filter fun j => ∃ k < u, Link q L ρ k j

def rest (q : ℕ → ℝ) (L ρ : ℝ) (u n : ℕ) :=
  Finset.Ico u n \ explained q L ρ u n

theorem single_window (hq : ∀ i, 1 ≤ q i) (hL : 0 ≤ L) (hp : 0 ≤ ρ)
    (h : (explained q L ρ u n).Nonempty) :
    ∃ k < u, explained q L ρ u n ⊆ window q (2*L) ρ k n := by
  let G := (Finset.range u).filter fun k => ∃ j ∈ Finset.Ico u n, Link q L ρ k j
  have he : G.Nonempty := by
    obtain ⟨j,hj⟩ := h
    obtain ⟨hu,k,hk,hl⟩ := Finset.mem_filter.mp hj
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,j,hu,hl⟩⟩
  obtain ⟨k,hk,hm⟩ := Finset.exists_max_image G q he
  obtain ⟨hku,s,hs,hh⟩ := Finset.mem_filter.mp hk
  have hk' := Finset.mem_range.mp hku
  refine ⟨k,hk',?_⟩
  intro j hj
  obtain ⟨hu,i,hi,hl⟩ := Finset.mem_filter.mp hj
  have hj' := Finset.mem_Ico.mp hu
  have hg := hm i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,j,hu,hl⟩)
  have hc := zero_lt_one.trans_le (hq i)
  have hm' := mul_le_mul_of_nonneg_left (Real.log_le_log hc hg) hL
  have his : (i:ℝ) ≤ s := by
    exact_mod_cast (hi.le.trans (Finset.mem_Ico.mp hs).1)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj'.2,hk'.trans_le hj'.1,
    by linarith [hh.window,hl.window],hl.power.trans (Real.rpow_le_rpow hc.le hg hp)⟩

theorem prefix_bound (hq : ∀ i, 1 ≤ q i) (hL : 0 ≤ L) (hp : 0 ≤ ρ) (hr : ρ ≤ 1)
    (hu : u ≤ n) :
    ∑ j ∈ explained q L ρ u n, Real.log (q j) ≤
      min (delta q L ρ n) (2*L*(height q u)^2) := by
  by_cases h : (explained q L ρ u n).Nonempty
  · obtain ⟨k,hk,he⟩ := single_window hq hL hp h
    apply (Finset.sum_le_sum_of_subset_of_nonneg he
      (fun j _ _ => Real.log_nonneg (hq j))).trans
    apply le_min
    · exact Finset.le_sup' (fun k => ∑ j ∈ window q (2*L) ρ k n, Real.log (q j))
        (Finset.mem_range.mpr (by omega))
    · have hh := log_le_height (q := q) hk
      exact (window_sum hq (by positivity : 0 ≤ 2*L) hr k n).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (hq k)) (by linarith) 2)
          (by positivity))
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
  exact le_min (delta_nonneg hq L ρ n) (by positivity)

theorem split_mass (q : ℕ → ℝ) (L ρ : ℝ) (hu : u ≤ n) :
    mass q n = mass q u + (∑ j ∈ explained q L ρ u n, Real.log (q j)) +
      ∑ j ∈ rest q L ρ u n, Real.log (q j) := by
  have he := Finset.sum_sdiff (f := fun j => Real.log (q j))
    (show explained q L ρ u n ⊆ Finset.Ico u n from Finset.filter_subset _ _)
  rw [Finset.sum_Ico_eq_sub _ hu] at he
  unfold rest mass
  linarith

end LeanLibrary.DropCover
