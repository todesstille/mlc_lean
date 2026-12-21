module

public import LeanLibrary.ComplexDynamics.BackwardProgress.Gain

/-! BackwardProgress — Score. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BackwardProgress

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

def weight (b t : ℝ) := 288/(b*t)
def score (σ b t : ℝ) (u : ℂ) := σ*u.im + weight b t*(1-‖u‖^2)

theorem weight_pos (hb : 0 < b) (ht : 0 < t) : 0 < weight b t := by
  unfold weight; positivity

theorem increment (g : Window a σ R b C t) (hz : Point R z) (hw : Point R (step a z))
    (hu : 1/2 ≤ ‖disk a (step a z)‖) :
    t*σ^2/2 ≤ score σ b t (disk a z) - score σ b t (disk a (step a z)) := by
  have hs := g.shape.pos
  have hb := g.pos
  have ht := g.speed
  have hr := mul_le_mul_of_nonneg_left (rise (control g hz hw)
    (relation g.shape hz hw) hs) hs.le
  have hx := mul_le_mul_of_nonneg_left (gain g hz hw hu) (weight_pos hb ht).le
  have hi (r : ℝ) : t*σ^2/2 ≤ σ*(t*σ-6*σ*r) + weight b t*(b*σ^2*r^2/16) := by
    unfold weight
    field_simp
    linarith [sq_nonneg (6*r-t)]
  unfold score
  linarith [hi ‖1-disk a (step a z)‖]

theorem lower (hs : 0 < σ) (hb : 0 < b) (ht : 0 < t) (hu : ‖u‖ ≤ 1) :
    -σ ≤ score σ b t u := by
  have hi := (abs_le.mp ((abs_im_le_norm u).trans hu)).1
  unfold score
  have hm : 0 ≤ 1-‖u‖^2 := by nlinarith [norm_nonneg u]
  nlinarith [mul_nonneg (weight_pos hb ht).le hm]

theorem upper (hs : 0 < σ) (hb : 0 < b) (ht : 0 < t) (hu : ‖u‖ ≤ 1)
    (hl : 1-‖u‖ ≤ L*σ) : score σ b t u ≤ (1+2*L*weight b t)*σ := by
  have hi := (im_le_norm u).trans hu
  have hm : 1-‖u‖^2 ≤ 2*L*σ := by nlinarith [sq_nonneg (1-‖u‖)]
  unfold score
  linarith [mul_le_mul_of_nonneg_left hi hs.le, mul_le_mul_of_nonneg_left hm (weight_pos hb ht).le]

end LeanLibrary.BackwardProgress
