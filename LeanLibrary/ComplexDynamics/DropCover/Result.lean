module

public import LeanLibrary.ComplexDynamics.DropCover.Prefix

/-! DropCover — Result. -/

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

theorem paid_sum (hq : ∀ i, 1 ≤ q i) (hL : 0 ≤ L)
    (he : L * Real.log (q k) * (q k)^ρ ≤ q k) (n : ℕ) :
    ∑ j ∈ insert k (window q L ρ k n), q j ≤ 2*q k := by
  have hn : k ∉ window q L ρ k n :=
    fun h => (Nat.lt_irrefl k) (Finset.mem_filter.mp h).2.prior
  rw [Finset.sum_insert hn]
  have hs := Finset.sum_le_card_nsmul (window q L ρ k n) q ((q k)^ρ)
    (fun j hj => (Finset.mem_filter.mp hj).2.power)
  rw [nsmul_eq_mul] at hs
  have hh := hs.trans (mul_le_mul_of_nonneg_right (window_card hq hL ρ k n)
    (Real.rpow_nonneg (zero_le_one.trans (hq k)) ρ))
  linarith

/-- A cover can overlap, since all its charges are nonnegative. -/
theorem sum_cover {G : Finset ℕ} {W : ℕ → Finset ℕ} (hq : ∀ i, 0 ≤ q i)
    (h : ∀ j ∈ F, ∃ k ∈ G, j ∈ W k) :
    ∑ j ∈ F, q j ≤ ∑ k ∈ G, ∑ j ∈ W k, q j := by
  have hn (k j : ℕ) : 0 ≤ if j ∈ W k then q j else 0 := by split <;> simp [hq]
  calc
    _ ≤ ∑ j ∈ F, ∑ k ∈ G, if j ∈ W k then q j else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨k,hk,hj⟩ := h j hj
      exact (ite_eq_left hj).symm.le.trans (Finset.single_le_sum (fun k _ => hn k j) hk)
    _ = ∑ k ∈ G, ∑ j ∈ F ∩ W k, q j := by rw [Finset.sum_comm]; simp only [Finset.sum_ite_mem]
    _ ≤ _ := Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset_of_nonneg
      Finset.inter_subset_right (fun j _ _ => hq j)

theorem rest_sum (hq : ∀ i, 1 ≤ q i) (hL : 0 ≤ L) (hr : ρ < 1)
    (h : Predecessors q f u n L ρ) (hf : ∀ i, 0 ≤ f i)
    (he : ∀ k < n, span L ρ * Real.log (q k) * (q k)^ρ ≤ q k) :
    ∑ j ∈ rest q (span L ρ) ρ u n, q j ≤ 4 * ∑ k ∈ Finset.Ico u n, f k := by
  let G := (Finset.Ico u n).filter fun k => q k ≤ 2*f k
  let W := fun k => insert k (window q (span L ρ) ρ k n)
  have hc : ∀ j ∈ rest q (span L ρ) ρ u n, ∃ k ∈ G, j ∈ W k := by
    intro j hj
    obtain ⟨hj',hh⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hu,hn⟩ := Finset.mem_Ico.mp hj'
    rcases h.cover hL hr (fun i _ => hq i) hu hn with hg|⟨k,hk,hp,hk'⟩
    · exact False.elim (hh (Finset.mem_filter.mpr ⟨hj',hg⟩))
    refine ⟨k,Finset.mem_filter.mpr ⟨hk,hp⟩,Finset.mem_insert.mpr ?_⟩
    exact hk'.imp Eq.symm fun e => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,e⟩
  apply (sum_cover (fun j => zero_le_one.trans (hq j)) hc).trans
  calc
    _ ≤ ∑ k ∈ G, 4*f k := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hh,hp⟩ := Finset.mem_filter.mp hk
      have hs := paid_sum (L := span L ρ) hq (div_nonneg hL (by linarith)) (he k (Finset.mem_Ico.mp hh).2) n
      unfold W
      linarith
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun j _ _ => hf j)) (by norm_num)

end LeanLibrary.DropCover
