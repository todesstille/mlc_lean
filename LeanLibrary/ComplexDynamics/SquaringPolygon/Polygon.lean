module

public import LeanLibrary.ComplexDynamics.SquaringPolygon.Squaring

/-! SquaringPolygon — Polygon. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SquaringPolygon

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
variable {x y t s : ℝ} {w z : ℂ} {n m : ℕ} {k : ℤ}

/-- The horizontal shoulders at height 1/16 are excluded except
for the open middle segment. -/
def polygon : Set ℂ := {z | 0 < z.re ∧ z.re < height ∧ z.re < z.im ∧
  z.im < 1-z.re ∧ (height/2 < z.re ∨ |z.im-1/2| < z.re)}

theorem open_polygon : IsOpen polygon := by
  unfold polygon
  exact (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_re continuous_im).inter
        ((isOpen_lt continuous_im (continuous_const.sub continuous_re)).inter
        ((isOpen_lt continuous_const continuous_re).union
          (isOpen_lt (continuous_im.sub continuous_const).abs continuous_re)))))

theorem angles (hz : z ∈ polygon) : 0 < z.im ∧ z.im < 1 :=
  ⟨hz.1.trans hz.2.2.1,hz.2.2.2.1.trans (sub_lt_self _ hz.1)⟩

theorem bounded_polygon : Bornology.IsBounded polygon := by
  apply (show Bornology.IsBounded (closedBall (0:ℂ) 2) from isBounded_closedBall).subset
  intro z hz
  rw [mem_closedBall_zero_iff]
  apply (norm_le_abs_re_add_abs_im _).trans
  obtain ⟨h₁,h₂⟩ := angles hz
  rw [abs_of_pos hz.1,abs_of_pos h₁]
  have hh : z.re < 1/8 := hz.2.1
  linarith

theorem fold_self (hz : z ∈ polygon) : fold z = z :=
  fold_eq (angles hz).1.le (angles hz).2

theorem visit : fold z ∈ polygon ↔ 0 < z.re ∧ inside z ∧ out (2*z) := by
  simp only [polygon,mem_ofPred_eq,fold_re,fold_im,inside,out,height,two_mul,add_re,add_im]
  rw [← two_mul z.im,twice_fract,abs_lt]
  split_ifs <;> constructor
  all_goals
    rintro h
    rcases h with ⟨h₁,h₂,h₃⟩
    first
    | obtain ⟨h₄,h₅,h₆⟩ := h₃
      refine ⟨h₁,⟨h₂,h₄,h₅⟩,?_⟩
      rcases h₆ with h|h <;> first | left;linarith | right;left;linarith | right;right;linarith
    | obtain ⟨h₄,h₅,h₆⟩ := h₂
      refine ⟨h₁,h₄,h₅,h₆,?_⟩
      rcases h₃ with h|h|h <;> first | left;linarith | right;constructor <;> linarith

theorem seam_middle (hx : z.re = 1/16) :
    z ∈ polygon ↔ |z.im-1/2| < 1/16 := by
  simp only [polygon,mem_ofPred_eq,hx,height,abs_lt]
  constructor
  · rintro ⟨_,_,_,_,h|h⟩
    · linarith
    · exact h
  · intro h
    exact ⟨by norm_num,by norm_num,by linarith,by linarith,Or.inr h⟩

theorem axis (ht : 0 < t) (ht' : t < height) : (t:ℂ) + I/2 ∈ polygon := by
  simp only [polygon,mem_ofPred_eq,add_re,add_im,ofReal_re,ofReal_im,div_ofNat_re,div_ofNat_im,
    I_re,I_im,zero_div,add_zero,zero_add,sub_self,abs_zero]
  unfold height at *
  exact ⟨ht,ht',by linarith,by linarith,Or.inr ht⟩

end LeanLibrary.SquaringPolygon
