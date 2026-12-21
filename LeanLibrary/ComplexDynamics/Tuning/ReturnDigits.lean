module

public import LeanLibrary.ComplexDynamics.Tuning.CenterTest

/-! Two inverse branches of the angular return on the characteristic interval. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.CharacteristicGap
open LeanLibrary.DynamicalRays LeanLibrary.ExteriorSector LeanLibrary.WindowPullback
open LeanLibrary.GapParameters LeanLibrary.ExternalEscape LeanLibrary.WindowFrontier
open LeanLibrary.InnerDirections

variable {w u v : ℂ} {m n j k : ℕ} {α β : ℝ}

theorem iter_squareIter (n j : ℕ) (u : ℂ) :
    (squareIter n)^[j] u = squareIter (n*j) u := by
  induction j with
  | zero => simp [squareIter]
  | succ j ih =>
    rw [iterate_succ_apply', ih, Nat.mul_succ]
    simp only [squareIter, ← pow_mul, pow_add]

theorem gap_injective (hu : β < α+1) : InjOn direction (Icc α β) := by
  intro t ht r hr he
  rcases lt_trichotomy t r with h|h|h
  · exact (arc_end_distinct h (by linarith [ht.1,hr.2]) he).elim
  · exact h
  · exact (arc_end_distinct h (by linarith [ht.2,hr.1]) he.symm).elim

theorem wake_long (h : WakeData α β m w) : 1 < m+1 := by
  obtain ⟨_,hg⟩ := (root_portrait h).2
  by_contra! hle
  have he : m+1 = 1 := by omega
  have ha := period_of_return hg.leftReturn
  have hb := period_of_return hg.rightReturn
  rw [he] at ha hb
  exact arc_end_distinct hg.lower hg.upper
    ((LeanLibrary.DividingFixedPoint.one_direction.2 _ ha.1
      (by simpa [squareIter] using ha.2)).trans
      (LeanLibrary.DividingFixedPoint.one_direction.2 _ hb.1
      (by simpa [squareIter] using hb.2)).symm)

theorem scale_gt_two (h : WakeData α β m w) : 2 < (2:ℝ)^(m+1) := by
  simpa using pow_lt_pow_right₀ (show (1:ℝ) < 2 by norm_num) (wake_long h)

def pullAngle (α β : ℝ) (m : ℕ) (b : Bool) (t : ℝ) : ℝ :=
  let e := if b then β else α
  e + (t-e)/(2:ℝ)^(m+1)

def digitArc (α β : ℝ) (m : ℕ) (b : Bool) :=
  direction '' (pullAngle α β m b '' Icc α β)

def closedWindows (α β : ℝ) (m : ℕ) :=
  digitArc α β m false ∪ digitArc α β m true

def openWindows (α β : ℝ) (m : ℕ) :=
  gapArc α (leftInner α β m) ∪ gapArc (rightInner α β m) β

theorem pull_interval (α β : ℝ) (m : ℕ) (b : Bool) :
    pullAngle α β m b '' Icc α β =
      if b then Icc (rightInner α β m) β else Icc α (leftInner α β m) := by
  have hz : (0:ℝ) < 2^(m+1) := by positivity
  have hf (u v t : ℝ) : u ≤ v+(t-v)/(2:ℝ)^(m+1) ↔ (u-v)*2^(m+1) ≤ t-v := by
    rw [← le_div_iff₀ hz]; constructor <;> intro <;> linarith
  have hg (u v t : ℝ) : v+(t-v)/(2:ℝ)^(m+1) ≤ u ↔ t-v ≤ (u-v)*2^(m+1) := by
    rw [← div_le_iff₀ hz]; constructor <;> intro <;> linarith
  ext t
  cases b <;> simp only [pullAngle, Bool.false_eq_true, ite_false, ite_true,
    mem_image, mem_Icc, leftInner, rightInner]
  · constructor
    · rintro ⟨s,⟨hs,ht⟩,rfl⟩
      exact ⟨le_add_of_nonneg_right (div_nonneg (by linarith) hz.le),
        add_le_add_right (div_le_div_of_nonneg_right (by linarith) hz.le) _⟩
    · rintro ⟨ht,hu⟩
      refine ⟨α + (t-α)*2^(m+1),⟨le_add_of_nonneg_right (mul_nonneg (by linarith) hz.le),?_⟩,?_⟩
      · linarith [(hf t α β).mp hu]
      · field_simp
        ring
  · constructor
    · rintro ⟨s,⟨hs,ht⟩,rfl⟩
      rw [sub_eq_add_neg, ← neg_div, neg_sub]
      exact ⟨add_le_add_right (div_le_div_of_nonneg_right (by linarith) hz.le) _,
        add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hz.le)⟩
    · rintro ⟨ht,hu⟩
      rw [sub_eq_add_neg, ← neg_div, neg_sub] at ht
      refine ⟨β + (t-β)*2^(m+1), ⟨?_,add_le_of_nonpos_right
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz.le)⟩,?_⟩
      · linarith [(hg t β α).mp ht]
      · field_simp
        ring

theorem digit_bounds (h : WakeData α β m w) :
    α < leftInner α β m ∧ leftInner α β m < rightInner α β m ∧ rightInner α β m < β := by
  obtain ⟨_,hg⟩ := (root_portrait h).2
  have hl := hg.lower
  have hp := scale_gt_two h
  have ht := div_lt_iff₀ (show (0:ℝ) < 2^(m+1) by positivity) |>.mpr
    (show β-α < (β-α)/2*2^(m+1) by nlinarith)
  have he : 0 < (β-α)/2^(m+1) := by positivity
  unfold leftInner rightInner
  exact ⟨by linarith, by linarith, by linarith⟩

theorem pull_maps (h : WakeData α β m w) (b : Bool) :
    MapsTo (pullAngle α β m b) (Icc α β) (Icc α β) := by
  change Icc α β ⊆ pullAngle α β m b ⁻¹' Icc α β
  rw [← image_subset_iff, pull_interval]
  obtain ⟨h1,h2,h3⟩ := digit_bounds h
  split
  · exact Icc_subset_Icc (h1.trans h2).le le_rfl
  · exact Icc_subset_Icc le_rfl (h2.trans h3).le

theorem pull_direction (h : WakeData α β m w) (b : Bool) (t : ℝ) :
    squareIter (m+1) (direction (pullAngle α β m b t)) = direction t := by
  obtain ⟨_,hg⟩ := (root_portrait h).2
  let e := if b then β else α
  have he : direction (angleAfter (m+1) e) = direction e := by
    dsimp [e]; split
    · exact hg.rightReturn
    · exact hg.leftReturn
  obtain ⟨k,hk⟩ := equal_phase_period he
  rw [← angle_power]
  change direction (2^(m+1)*(e+(t-e)/2^(m+1))) = _
  unfold angleAfter at hk
  rw [mul_add,mul_div_cancel₀ _ (by positivity), hk,
    show e + (k:ℝ) + (t-e) = t + k by ring]
  exact direction_periodic _ _

end LeanLibrary.Tuning
