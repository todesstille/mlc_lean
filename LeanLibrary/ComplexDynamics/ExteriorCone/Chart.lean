module

public import LeanLibrary.ComplexDynamics.AdjacentCuts.Result

/-! Relative distortion of the external uniformization in a logarithmic cone. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorCone

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays
open LeanLibrary.MandelbrotUniformization LeanLibrary.CriticalCoordinate
open LeanLibrary.HyperbolicComponents
open LeanLibrary.DiskRadical LeanLibrary.InnerMultiplier
variable {c u : ℂ} {a s t δ : ℝ}

def coord (u : ℂ) (s : ℝ) (z : ℂ) := u * Complex.exp (s * (z-1))
def chart (u : ℂ) (s : ℝ) := mandelPoint ∘ coord u s

theorem maps (hu : ‖u‖ = 1) (hs : 0 < s) : MapsTo (coord u s) disk puncturedBall := by
  intro z hz
  have he : z.re < 1 := z.re_le_norm.trans_lt (mem_ball_zero_iff.mp hz)
  have hc : ‖coord u s z‖ < 1 := by
    simp only [coord,norm_mul,hu,one_mul,norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,
      sub_zero,sub_re,one_re,Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg hs (sub_neg.mpr he)
  exact ⟨mem_ball_zero_iff.mpr hc,mul_ne_zero (norm_ne_zero_iff.mp (by rw [hu];norm_num))
    (Complex.exp_ne_zero _)⟩

theorem univalent (hu : ‖u‖ = 1) (hs : 0 < s) (ht : s ≤ 1) :
    AnalyticOnNhd ℂ (chart u s) disk ∧ InjOn (chart u s) disk := by
  have hb (z : ℂ) (hz : z ∈ disk) :
      -Real.pi < ((s:ℂ)*(z-1)).im ∧ ((s:ℂ)*(z-1)).im ≤ Real.pi := by
    simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,sub_im,one_im,sub_zero]
    have hi : |s*z.im| < 1 := by
      rw [abs_mul,abs_of_pos hs]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht)
        ((abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hi
    constructor <;> linarith [Real.pi_gt_three]
  constructor
  · intro z hz
    refine (mandel_regular (maps hu hs hz)).1.comp ?_
    unfold coord
    fun_prop
  intro z hz w hw he
  have hh := congrArg parameterCoord he
  simp only [chart,comp_apply,mandel_right (maps hu hs hz),mandel_right (maps hu hs hw)] at hh
  have hn := norm_ne_zero_iff.mp (show ‖u‖ ≠ 0 by rw [hu]; norm_num)
  exact sub_left_inj.mp (mul_left_cancel₀ (ofReal_ne_zero.mpr hs.ne')
    (Complex.exp_inj_of_neg_pi_lt_of_le_pi (hb z hz).1 (hb z hz).2
      (hb w hw).1 (hb w hw).2 (mul_left_cancel₀ hn hh)))

end LeanLibrary.ExteriorCone
