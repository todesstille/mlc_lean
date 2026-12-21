module

public import LeanLibrary.ComplexDynamics.WindowOscillation.Result

/-! Control the pulled-back lift by the physical weak derivative density. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetVariation








open Complex Function Set Filter Metric MeasureTheory TauCeti Green Topology
variable {a b c d l r u v x y δ : ℝ} {g : ℂ → ℝ} {z w : ℂ}

open LeanLibrary.WindowSlices
variable {F H : ℂ → ℂ} {M : ℝ}

open LeanLibrary.WindowOscillation

open LeanLibrary.LiftSmoothing
variable {D : ℂ → ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}

open LeanLibrary.Beltrami
variable {T : ℝ} {K : Set ℂ}

def weight (D F : ℂ → ℂ) (T : ℝ) (z : ℂ) :=
  ‖deriv D z‖^2 * density (fderiv ℝ F) (D z) / T

theorem cost_nonneg (D F : ℂ → ℂ) (hT : 0 < T) (z : ℂ) :
    0 ≤ weight D F T z :=
  div_nonneg (mul_nonneg (sq_nonneg _) (nonneg ..)) hT.le

theorem continuous (hd : AnalyticOnNhd ℂ D K) (hf : ContDiff ℝ 1 F) (T : ℝ) :
    ContinuousOn (weight D F T) K :=
  ((hd.deriv.continuousOn.norm.pow 2).mul
    ((cost_cont hf).comp_continuousOn hd.continuousOn)).div_const _

theorem apply_bound (E : ℂ → ℂ →L[ℝ] ℂ) (w z : ℂ) : ‖E z w‖ ≤ ‖w‖*density E z := by
  have hw : w = w.re • (1:ℂ) + w.im • I := by simp [Complex.real_smul]
  calc
    ‖E z w‖ = ‖w.re • (E z 1) + w.im • (E z I)‖ := by
      rw [← map_smul,← map_smul,← map_add,← hw]
    _ ≤ _ := by
      refine (norm_add_le ..).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,density,mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (abs_re_le_norm _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (abs_im_le_norm _) (norm_nonneg _))

theorem image_cost (hd : AnalyticOnNhd ℂ D K) (hk : IsCompact K) (hi : InjOn D K)
    (F : ℂ → ℂ) (T : ℝ) :
    (∫ z in K, weight D F T z) = (∫ z in D '' K, density (fderiv ℝ F) z)/T := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hk.measurableSet
    (fun z hz => ((hd z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
    hi,← integral_div]
  refine setIntegral_congr_fun hk.measurableSet (fun z hz => ?_)
  have ha := (hd _ hz).differentiableAt
  rw [weight,fderiv_eq_wirtingerPartsCLM,wirtinger_det,ha.conjWirtingerDeriv_eq_zero,
    ha.wirtingerDeriv_eq_fderiv,fderiv_apply_one_eq_deriv,zero_apply,norm_zero,
    zero_pow (by decide : 2 ≠ 0),sub_zero,abs_of_nonneg (sq_nonneg _),smul_eq_mul]

end LeanLibrary.SheetVariation
