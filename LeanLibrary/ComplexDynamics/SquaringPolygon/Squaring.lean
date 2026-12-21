module

public import LeanLibrary.ComplexDynamics.LiftDifferentials.Result

/-! Part I §§5–6. Model polygon and uniqueness of a visit under squaring. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SquaringPolygon

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
variable {x y t s : ℝ} {w z : ℂ} {n m : ℕ} {k : ℤ}

/-- Height in turns is the real part. The imaginary part is an angle,
also in turns. The model extends periodically in the imaginary direction. -/
def height : ℝ := 1/8

def inside (z : ℂ) : Prop :=
  z.re < height ∧ z.re < Int.fract z.im ∧ Int.fract z.im < 1-z.re

def out (z : ℂ) : Prop :=
  height < z.re ∨ Int.fract z.im < z.re ∨ 1-z.re < Int.fract z.im

def seam (z : ℂ) : Prop :=
  z.re = height ∨ Int.fract z.im = z.re ∨ Int.fract z.im = 1-z.re

def fold (z : ℂ) : ℂ := (z.re:ℂ) + Int.fract z.im * I

theorem fold_re (z : ℂ) : (fold z).re = z.re := by simp [fold]

theorem fold_im (z : ℂ) : (fold z).im = Int.fract z.im := by simp [fold]

theorem fold_eq (hz : 0 ≤ z.im) (hz' : z.im < 1) : fold z = z := by
  apply Complex.ext
  · rw [fold_re]
  · rw [fold_im,Int.fract_eq_self.mpr ⟨hz,hz'⟩]

theorem inside_not_out (hi : inside z) (ho : out z) : False := by
  unfold inside out at *
  rcases ho with h|h|h <;> linarith

theorem seam_of_contact (hi : ¬inside z) (ho : ¬out z) : seam z := by
  unfold inside out seam at *
  grind

theorem twice_fract (x : ℝ) :
    Int.fract (2*x) = if Int.fract x < 1/2 then 2*Int.fract x else 2*Int.fract x-1 := by
  have he : Int.fract (2*x) = Int.fract (2*Int.fract x) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨2*⌊x⌋,?_⟩
    rw [Int.fract]
    push_cast
    ring
  rw [he]
  have hl := Int.fract_nonneg x
  have hr := Int.fract_lt_one x
  split_ifs with h
  · exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  · rw [← Int.fract_eq_self.mpr (show 0 ≤ 2*Int.fract x - 1 ∧ 2*Int.fract x-1 < 1 from
      ⟨by linarith,by linarith⟩)]
    exact Int.fract_eq_fract.mpr ⟨1,by push_cast;ring⟩

theorem inside_back (h : inside (2*z)) : inside z := by
  simp only [inside,height,two_mul,add_re,add_im] at *
  rw [← two_mul z.im,twice_fract] at h
  have hl := Int.fract_nonneg z.im
  have hr := Int.fract_lt_one z.im
  split_ifs at h <;> refine ⟨by linarith,by linarith,by linarith⟩

theorem out_forward (h : out z) : out (2*z) := by
  simp only [out,height,two_mul,add_re,add_im] at *
  rw [← two_mul z.im,twice_fract]
  split_ifs <;> rcases h with h|h|h <;> first | left;linarith | right;left;linarith | right;right;linarith

end LeanLibrary.SquaringPolygon
