module

public import LeanLibrary.ComplexDynamics.DropPredecessors.Intervals

/-! DropPredecessors — Maximum. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DropPredecessors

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

/-- Ties go to the first of the two neighboring positions. -/
def winner (q : ℕ → ℝ) (i : ℕ) := if q (i+1) ≤ q i then i else i+1

theorem winning (q : ℕ → ℝ) (i : ℕ) :
    (winner q i = i ∨ winner q i = i+1) ∧ pairSum q i ≤ 2*q (winner q i) := by
  unfold winner pairSum
  split
  · exact ⟨Or.inl rfl,by linarith⟩
  · exact ⟨Or.inr rfl,by linarith⟩

theorem near_bounds (hq : ∀ i < n, 4 ≤ q i) (hd : 1 ≤ d) (hk : 1 ≤ K)
    (hj : j < n) (hi : i ∈ nearSet q d K j) :
    winner q i < j ∧ (j:ℝ)-i ≤ 4*K * Real.log (q (winner q i)) ∧
      (j:ℝ)-winner q i ≤ 4*K * Real.log (q (winner q i)) := by
  obtain ⟨he,hs⟩ := mem_near.mp hi
  obtain ⟨ha,hb⟩ := winning q i
  have hw : winner q i < j := by omega
  have h4 := hq _ (hw.trans hj)
  have hl := log_four h4
  have hp : 0 < pairSum q i := by
    unfold pairSum
    linarith [hq i (by omega),hq (i+1) (by omega)]
  have hg := Real.log_le_log hp hb
  rw [Real.log_mul (by norm_num) (by linarith)] at hg
  have hh : ell q i ≤ 3 * Real.log (q (winner q i)) := by
    unfold ell
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h1 := one_le_mul_of_one_le_of_one_le hk hl
  have ht := hs.trans_le (mul_le_mul_of_nonneg_left hh (by linarith))
  push_cast at ht
  have h2 : (i:ℝ) ≤ winner q i := by exact_mod_cast (show i ≤ winner q i by omega)
  exact ⟨hw,by linarith,by linarith⟩

theorem near_max (hq : ∀ i < n, 4 ≤ q i) (hd : 1 ≤ d) (hk : 1 ≤ K)
    (ha : 0 ≤ α) (hj : j < n) (hne : (nearSet q d K j).Nonempty) :
    ∃ k < j, (j:ℝ)-k ≤ 4*K*Real.log (q k) ∧
      ∑ i ∈ nearSet q d K j, (pairSum q i)^α ≤
        (4*K*Real.log (q k)) * ((2:ℝ)^α * (q k)^α) := by
  obtain ⟨l,hl,hm⟩ := Finset.exists_max_image _ (fun i => q (winner q i)) hne
  obtain ⟨hw,_,hl'⟩ := near_bounds hq hd hk hj hl
  let k := winner q l
  have h4 := hq k (hw.trans hj)
  have hp : 0 < q k := by linarith
  have hc : ((nearSet q d K j).card:ℝ) ≤ 4*K*Real.log (q k) := by
    apply before_card (j := j) (by nlinarith [log_four h4])
    intro i hi
    obtain ⟨hg,he,_⟩ := near_bounds hq hd hk hj hi
    have hh := (mem_near.mp hi).1
    have hx : 0 < q (winner q i) := by linarith [hq _ (hg.trans hj)]
    exact ⟨by omega,he.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log hx (hm i hi)) (by linarith))⟩
  refine ⟨k,hw,hl',?_⟩
  rw [← Real.mul_rpow (by norm_num) hp.le]
  have hs : ∀ i ∈ nearSet q d K j, (pairSum q i)^α ≤ (2*q k)^α := by
    intro i hi
    have hh := (mem_near.mp hi).1
    apply Real.rpow_le_rpow _ ((winning q i).2.trans
      (mul_le_mul_of_nonneg_left (hm i hi) (by norm_num))) ha
    unfold pairSum
    linarith [hq i (by omega),hq (i+1) (by omega)]
  have he := Finset.sum_le_card_nsmul _ _ _ hs
  rw [nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right hc (by positivity))

end LeanLibrary.DropPredecessors
