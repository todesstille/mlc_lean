module

public import LeanLibrary.ComplexDynamics.SquaringPolygon.Polygon

/-! SquaringPolygon — Domain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SquaringPolygon

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
variable {x y t s : ℝ} {w z : ℂ} {n m : ℕ} {k : ℤ}

theorem star (ht : height/2 < t) (ht' : t < height) :
    StarConvex ℝ ((t:ℂ)+I/2) polygon := by
  have ht₀ := lt_trans (show 0 < height/2 by unfold height;norm_num) ht
  apply (starConvex_iff_forall_pos (axis ht₀ ht')).mpr
  intro z hz a b ha hb he
  obtain ⟨hl,hh,hi,hj,hk⟩ := hz
  simp only [polygon,mem_ofPred_eq,add_re,add_im,smul_re,smul_im,ofReal_re,ofReal_im,
    div_ofNat_re,div_ofNat_im,I_re,I_im,zero_div,add_zero,zero_add,smul_eq_mul]
  unfold height at *
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · nlinarith [mul_lt_mul_of_pos_left hh hb,mul_lt_mul_of_pos_left ht' ha]
  · nlinarith [mul_lt_mul_of_pos_left hi hb]
  · nlinarith [mul_lt_mul_of_pos_left hj hb]
  · rcases hk with h|h
    · left
      nlinarith [mul_lt_mul_of_pos_left h hb,mul_lt_mul_of_pos_left ht ha]
    · right
      rw [abs_lt] at h ⊢
      constructor <;> nlinarith [mul_lt_mul_of_pos_left h.1 hb,mul_lt_mul_of_pos_left h.2 hb]

theorem simply_connected : IsSimplyConnected polygon := by
  have h : height/2 < 3/32 := by unfold height;norm_num
  have g : 3/32 < height := by unfold height;norm_num
  exact (star h g).isSimplyConnected ⟨_,axis (by norm_num) g⟩

/-- All terminal truncations and the full polygon have a common
star center. -/
theorem truncated (ht : t < height) :
    IsSimplyConnected (polygon ∩ {z | t < z.re}) := by
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt ht
    (by unfold height;norm_num : height/2 < height))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hy
  have h : StarConvex ℝ ((y:ℂ)+I/2) (polygon ∩ {z | t < z.re}) := by
    rintro z ⟨hz,ht'⟩ a b ha hb he
    refine ⟨star h₂ hy' hz ha hb he,?_⟩
    change t < z.re at ht'
    simp only [mem_ofPred_eq,add_re,smul_re,ofReal_re,div_ofNat_re,I_re,zero_div,add_zero,smul_eq_mul]
    rcases ha.eq_or_lt with rfl|ha'
    · simpa [show b=1 by linarith] using ht'
    · nlinarith [mul_lt_mul_of_pos_left h₁ ha',mul_le_mul_of_nonneg_left ht'.le hb]
  apply h.isSimplyConnected
  exact ⟨_,axis (by unfold height at h₂; linarith) hy',by simpa using h₁⟩

end LeanLibrary.SquaringPolygon
