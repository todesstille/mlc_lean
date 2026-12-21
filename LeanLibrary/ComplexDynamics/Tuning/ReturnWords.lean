module

public import LeanLibrary.ComplexDynamics.Tuning.ReturnDigits

/-! Periodic words in the two closed angular windows. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.DynamicalRays
open LeanLibrary.ExternalEscape LeanLibrary.InnerDirections

variable {w x y z u : ℂ} {m i j k N : ℕ} {α β : ℝ}

theorem left_digit (α β : ℝ) (m : ℕ) :
    digitArc α β m false = direction '' Icc α (leftInner α β m) := by
  simp [digitArc, pull_interval]

theorem right_digit (α β : ℝ) (m : ℕ) :
    digitArc α β m true = direction '' Icc (rightInner α β m) β := by
  simp [digitArc, pull_interval]

theorem digit_disjoint (h : WakeData α β m w) :
    Disjoint (digitArc α β m false) (digitArc α β m true) := by
  obtain ⟨_,hg⟩ := (root_portrait h).2
  obtain ⟨h1,h2,h3⟩ := digit_bounds h
  rw [left_digit,right_digit]
  apply disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  have he' := gap_injective hg.upper ⟨(h1.trans h2).le.trans ht.1,ht.2⟩
    ⟨hs.1,hs.2.trans (h2.trans h3).le⟩ he
  linarith [hs.2,ht.1]

def readDigit (α β : ℝ) (m : ℕ) (u : ℂ) : Bool := by
  classical
  exact decide (u ∈ digitArc α β m true)

theorem read_digit (h : WakeData α β m w) {b : Bool} (hu : u ∈ digitArc α β m b) :
    readDigit α β m u = b := by
  cases b
  · have hn := disjoint_left.mp (digit_disjoint h) hu
    simp [readDigit,hn]
  · simp [readDigit,hu]

def digits (α β : ℝ) (m N : ℕ) (u : ℂ) (i : Fin N) :=
  readDigit α β m ((squareIter (m+1))^[i.val] u)

/-- The last argument is the angle after the entire prescribed block. -/
def pullWord (α β : ℝ) (m : ℕ) : {N : ℕ} → (Fin N → Bool) → ℝ → ℝ
  | 0, _, t => t
  | N+1, s, t => pullAngle α β m (s 0) (pullWord α β m (fun i : Fin N => s i.succ) t)

theorem word_maps (h : WakeData α β m w) (s : Fin N → Bool) :
    MapsTo (pullWord α β m s) (Icc α β) (Icc α β) := by
  induction N with
  | zero => intro t ht; exact ht
  | succ k ih =>
    intro t ht
    exact pull_maps h (s 0) (ih (fun i => s i.succ) ht)

theorem word_continuous (α β : ℝ) (m : ℕ) (s : Fin N → Bool) :
    Continuous (pullWord α β m s) := by
  induction N with
  | zero => exact continuous_id
  | succ k ih =>
    have h := ih (fun i => s i.succ)
    simp only [continuous_iff_continuousAt] at *
    intro t
    simp only [pullWord, pullAngle]
    exact continuousAt_const.add (((h t).sub continuousAt_const).div_const _)

theorem word_difference (s : Fin N → Bool) (x y : ℝ) :
    pullWord α β m s x - pullWord α β m s y = (x-y)/((2:ℝ)^(m+1))^N := by
  induction N with
  | zero => simp [pullWord]
  | succ k ih =>
    simp only [pullWord,pullAngle,add_sub_add_left_eq_sub, ← sub_div, sub_sub_sub_cancel_right,
      ih (fun i => s i.succ),pow_succ, div_div]

theorem word_fixed (h : WakeData α β m w) (hn : 0 < N) (s : Fin N → Bool) :
    ∃! t, t ∈ Icc α β ∧ pullWord α β m s t = t := by
  obtain ⟨_,hg⟩ := (root_portrait h).2
  have ha := hg.lower.le
  have hc := (word_continuous α β m s).sub continuous_id
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' ha hc.continuousOn (show
      (0:ℝ) ∈ Icc (pullWord α β m s β-β) (pullWord α β m s α-α)
      from ⟨sub_nonpos.mpr (word_maps h s (right_mem_Icc.mpr ha)).2,
        sub_nonneg.mpr (word_maps h s (left_mem_Icc.mpr ha)).1⟩)
  have he' : pullWord α β m s t = t := sub_eq_zero.mp he
  refine ⟨t,⟨ht,he'⟩,?_⟩
  rintro x ⟨_,hx⟩
  have hq : (1:ℝ) < ((2:ℝ)^(m+1))^N := one_lt_pow₀ (by linarith [scale_gt_two h]) hn.ne'
  have hd := word_difference (α:=α) (β:=β) (m:=m) s x t
  rw [he',hx,eq_div_iff (by positivity)] at hd
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (x-t)*(((2:ℝ)^(m+1))^N-1) = 0 by linarith)).resolve_right
    (sub_pos.mpr hq).ne'

/-- The angular endpoint is an actual point of the closed characteristic
interval. The trace condition includes all intermediate returns. -/
theorem word_trace (h : WakeData α β m w) (s : Fin N → Bool) {t : ℝ} (ht : t ∈ Icc α β) :
    u = direction (pullWord α β m s t) ↔
    (squareIter (m+1))^[N] u = direction t ∧
      ∀ i : Fin N, (squareIter (m+1))^[i.val] u ∈ digitArc α β m (s i) := by
  induction N generalizing u with
  | zero => simp [pullWord]
  | succ k ih =>
    let r : Fin k → Bool := fun i => s i.succ
    have hr := word_maps h r ht
    constructor
    · intro he
      have ha : u = direction (pullAngle α β m (s 0) (pullWord α β m r t)) := he
      have hb : squareIter (m+1) u = direction (pullWord α β m r t) := ha ▸ pull_direction h _ _
      obtain ⟨hf,hg⟩ := (ih r).mp hb
      refine ⟨by rw [iterate_succ_apply]; exact hf,?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨_,⟨_,hr,rfl⟩,ha.symm⟩
      · simpa only [Fin.val_succ, iterate_succ_apply] using hg j
    · rintro ⟨hh,hj⟩
      rw [iterate_succ_apply] at hh
      have hv : squareIter (m+1) u = direction (pullWord α β m r t) :=
        (ih r).mpr ⟨hh,fun j => by simpa only [Fin.val_succ,iterate_succ_apply] using hj j.succ⟩
      obtain ⟨z,⟨a,hs,rfl⟩,he⟩ := hj 0
      change direction (pullAngle α β m (s 0) a) = u at he
      rw [← he,pull_direction h] at hv
      have hx := gap_injective (root_portrait h).2.choose_spec.upper hs hr hv
      rw [hx] at he
      exact he.symm

end LeanLibrary.Tuning
