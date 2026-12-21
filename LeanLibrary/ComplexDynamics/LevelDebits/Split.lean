module

public import LeanLibrary.ComplexDynamics.LevelDebits.Hypotheses

/-! LevelDebits — Split. -/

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

theorem telescoping (hs : y (j-d) j = κ*q j) (hl : y 0 j < κ*q j/2) :
    κ*q j/2 ≤ (∑ i ∈ nearSet q d K j, loss y (i+1) j) +
      ∑ i ∈ farSet q d K j, loss y (i+1) j := by
  have he := Finset.sum_filter_add_sum_filter_not (Finset.range (j-d))
    (fun i => (j:ℝ) - (i+1:ℕ) < K*ell q i) (fun i => loss y (i+1) j)
  simp only [not_lt] at he
  rw [nearSet,farSet,he]
  have hh := Finset.sum_range_sub (fun i => y i j) (j-d)
  apply le_trans _ (Finset.sum_le_sum (s := Finset.range (j-d))
    (f := fun i => y (i+1) j - y i j) (g := fun i => loss y (i+1) j)
    (fun i _ => le_max_right ..))
  rw [hh]
  linarith

theorem Near.split (g : Near q v n d K C α) (hq : ∀ i, 1 ≤ q i)
    (hc : 0 ≤ C) (hk : 0 < κ) (hj : j < n)
    (hs : entry q T κ v (j-d) j = κ*q j)
    (hl : entry q T κ v 0 j < κ*q j/2) :
    q j ≤ farDebit q (entry q T κ v) d K κ j +
      (2/κ*C) * ∑ i ∈ nearSet q d K j, (pairSum q i)^α := by
  have he := telescoping (K := K) hs hl
  have hh : (∑ i ∈ nearSet q d K j, loss (entry q T κ v) (i+1) j) ≤
      C * ∑ i ∈ nearSet q d K j, (pairSum q i)^α := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hp : 0 < pairSum q i := by unfold pairSum; linarith [hq i,hq (i+1)]
    obtain ⟨hb,ha⟩ := mem_near.mp hi
    exact entry_loss (mul_nonneg hc (Real.rpow_nonneg hp.le _)) (g i j hb hj ha)
  unfold farDebit
  rw [mul_assoc,← mul_add,div_mul_eq_mul_div,le_div_iff₀ hk]
  linarith

/-- Last half-full level in the original plane. -/
structure Cut (q : ℕ → ℝ) (κ : ℝ) (y : ℕ → ℕ → ℝ) (n d J : ℕ) : Prop where
  lower : d ≤ J
  upper : J < n
  half : κ*q J/2 ≤ y 0 J
  low : ∀ j, J < j → j < n → y 0 j < κ*q j/2

theorem cut (g : Settings A P n T κ) (s : AtDepth A d) (hd : d < n) :
    ∃ J, Cut P.q κ (row P n T κ) n d J := by
  let F := (Finset.Ico d n).filter fun j => κ*P.q j/2 ≤ row P n T κ 0 j
  have h : d ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,hd⟩,?_⟩
    have hs := g.seed s le_rfl hd.le
    rw [Nat.sub_self] at hs
    rw [hs]
    linarith [mul_pos g.pos (P.q_pos d)]
  have he : F.Nonempty := ⟨d,h⟩
  have hh := Finset.mem_filter.mp (F.max'_mem he)
  refine ⟨F.max' he,(Finset.mem_Ico.mp hh.1).1,(Finset.mem_Ico.mp hh.1).2,hh.2,?_⟩
  intro j hj hn
  by_contra! hge
  exact hj.not_ge (Finset.le_max' F j (Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hh.1).1.trans hj.le,hn⟩,hge⟩))

end LeanLibrary.LevelDebits
