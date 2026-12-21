module

public import LeanLibrary.ComplexDynamics.Surgery.Straighten
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Complex.Determinant
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.LinearAlgebra.Complex.Determinant

/-! Radial interpolation of a holomorphic annular covering with a rescaled power map. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

variable {d : ℕ} {q : ℂ → ℂ} {M r s : ℝ} {σ : ℝ → ℝ} {z : ℂ}

/-- In the inverted disk coordinate infinity corresponds to zero. -/
def blend (d : ℕ) (q : ℂ → ℂ) (σ : ℝ → ℝ) (M : ℝ) (z : ℂ) :=
  z ^ d * Complex.exp (σ (‖z‖^2) * (q z + M) - M)

def slope (d : ℕ) (q : ℂ → ℂ) (σ : ℝ → ℝ) (z : ℂ) :=
  (d:ℂ) + σ (‖z‖^2) * (z * deriv q z)

theorem blend_smooth (hq : AnalyticAt ℂ q z) (hs : ContDiff ℝ 1 σ) (d : ℕ) (M : ℝ) :
    ContDiffAt ℝ 1 (blend d q σ M) z := by
  have ht : ContDiffAt ℝ 1 (fun w : ℂ => (σ (‖w‖^2) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (hs.contDiffAt.comp z (contDiffAt_id.norm_sq ℝ))
  have hh : ContDiffAt ℝ 1 q z := hq.contDiffAt.restrict_scalars ℝ
  exact (contDiffAt_id.pow d).mul ((ht.mul (hh.add contDiffAt_const)).sub contDiffAt_const).cexp

theorem blend_direction (hq : AnalyticAt ℂ q z) (hs : ContDiff ℝ 1 σ)
    (hd : 0 < d) (M : ℝ) (w : ℂ) :
    fderiv ℝ (blend d q σ M) z (z*w) = blend d q σ M z *
      (slope d q σ z * w +
        (↑(deriv σ (‖z‖^2) * (2 * inner ℝ z (z*w))) : ℂ) * (q z + M)) := by
  let c (t : ℝ) := z + t • (z*w)
  have hc : HasDerivAt c (z*w) 0 := by
    simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const (z*w)).const_add z
  have hc0 : c 0 = z := by simp [c]
  have hq' : HasDerivAt q (deriv q z) (c 0) := hc0.symm ▸ hq.differentiableAt.hasDerivAt
  have hv := (((hs.differentiable one_ne_zero _).hasDerivAt.comp 0 hc.norm_sq).ofReal_comp)
  have hw := (hc.fun_pow d).fun_mul
    ((hv.fun_mul ((hq'.scomp 0 hc).add_const (M:ℂ))).sub_const (M:ℂ)).cexp
  have ha := ((blend_smooth hq hs d M).differentiableAt one_ne_zero).hasFDerivAt
  have hh : HasFDerivAt (blend d q σ M) (fderiv ℝ (blend d q σ M) z) (c 0) := by
    rw [hc0]; exact ha
  have he := (hh.comp_hasDerivAt 0 hc).unique hw
  rw [he]
  simp only [comp_apply,hc0,smul_eq_mul,blend,slope]
  obtain _|d := d
  · omega
  rw [Nat.succ_sub_one,pow_succ]
  ring

theorem radial_det {D : ℂ →L[ℝ] ℂ} {F A B : ℂ} {t : ℝ}
    (h1 : D z = F * (A + t * B)) (hI : D (z*I) = F * (A*I)) :
    D.det * ‖z‖^2 = ‖F‖^2 * (‖A‖^2 + t * (A.re * B.re + A.im * B.im)) := by
  let T := ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z).restrictScalars ℝ)
  rw [← ContinuousLinearMap.det_restrictScalars_smulRight_one z,← ContinuousLinearMap.det_comp]
  change (D.comp T).det = _
  rw [ContinuousLinearMap.det,LinearMap.det_complex]
  change (D (1*z)).re * (D (I*z)).im - (D (I*z)).re * (D (1*z)).im = _
  rw [one_mul,mul_comm I,h1,hI,Complex.sq_norm,Complex.sq_norm]
  simp [Complex.normSq_apply]
  ring

theorem blend_det (hq : AnalyticAt ℂ q z) (hs : ContDiff ℝ 1 σ)
    (hd : 0 < d) (M : ℝ) :
    let A := slope d q σ z
    let T := deriv σ (‖z‖^2) * (2 * ‖z‖^2)
    (fderiv ℝ (blend d q σ M) z).det * ‖z‖^2 =
      ‖blend d q σ M z‖^2 * (‖A‖^2 + T * (A.re * ((q z).re + M) + A.im * (q z).im)) := by
  have hh : inner ℝ z (z*I) = 0 := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
    change (z * I * conj z).re = 0
    simp
    ring
  have he := blend_direction hq hs hd M
  have h := radial_det (z:=z) (D:=fderiv ℝ (blend d q σ M) z) (F:=blend d q σ M z)
    (A:=slope d q σ z) (B:=q z + M) (t:=deriv σ (‖z‖^2) * (2 * ‖z‖^2))
    (by simpa only [mul_one,real_inner_self_eq_norm_sq] using he 1)
    (by simpa only [hh,mul_zero,Complex.ofReal_zero,zero_mul,add_zero] using he I)
  simpa only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero] using h

structure Cutoff (σ : ℝ → ℝ) (r s : ℝ) : Prop where
  smooth : ContDiff ℝ 1 σ
  mono : Monotone σ
  range : ∀ t, σ t ∈ Icc (0:ℝ) 1
  low : ∀ t ≤ r^2, σ t = 0
  high : ∀ t ≥ s^2, σ t = 1

theorem cutoff_exists (hr : 0 < r) (hs : r < s) : ∃ σ, Cutoff σ r s := by
  let c (t : ℝ) := (t - r^2) / (s^2 - r^2)
  have hp : 0 < s^2 - r^2 := by nlinarith
  have hc : Monotone c := fun x y h => div_le_div_of_nonneg_right (by gcongr) hp.le
  refine ⟨Real.smoothTransition ∘ c,Real.smoothTransition.contDiff.comp
    (by unfold c; fun_prop),Real.smoothTransition.monotone.comp hc,
    fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    fun t ht => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) hp.le),fun t ht => Real.smoothTransition.one_of_one_le ?_⟩
  exact (le_div_iff₀ hp).mpr (by linarith)

private theorem re_scale (t : ℝ) (w : ℂ) : ((t:ℂ)*w).re = t*w.re := by simp

theorem slope_pos (hs : Cutoff σ r s) (hd : 0 < d)
    (hx : 0 < ((d:ℂ) + z * deriv q z).re) : 0 < (slope d q σ z).re := by
  have hu := hs.range (‖z‖^2)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  simp only [slope,Complex.add_re,Complex.natCast_re,re_scale] at hx ⊢
  by_cases hn : σ (‖z‖^2) = 0
  · simpa [hn] using hd'
  nlinarith [mul_pos (lt_of_le_of_ne hu.1 (Ne.symm hn)) hx,hu.2]

theorem blend_small (hs : Cutoff σ r s) (hr : ‖z‖ ≤ r) (M : ℝ) :
    blend d q σ M z = z^d * Complex.exp (-(M:ℂ)) := by
  simp [blend,hs.low _ (pow_le_pow_left₀ (norm_nonneg _) hr 2)]

theorem blend_large (hs : Cutoff σ r s) (h : 0 ≤ s) (hr : s ≤ ‖z‖) (M : ℝ) :
    blend d q σ M z = z^d * Complex.exp (q z) := by
  simp [blend,hs.high _ (pow_le_pow_left₀ h hr 2)]

theorem blend_lt (hs : Cutoff σ r s) (hm : 0 ≤ M) (hz : ‖z‖ < 1)
    (hd : 0 < d) (he : ‖z^d * Complex.exp (q z)‖ < 1) : ‖blend d q σ M z‖ < 1 := by
  have ht := hs.range (‖z‖^2)
  simp only [blend,norm_mul,norm_pow,Complex.norm_exp,Complex.sub_re,
    re_scale,Complex.add_re,Complex.ofReal_re] at he ⊢
  rcases le_total 0 ((q z).re + M) with h|h
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (pow_nonneg (norm_nonneg _) _)) he
    nlinarith [ht.2]
  · have hl : σ (‖z‖^2) * ((q z).re + M) - M ≤ 0 := by nlinarith [ht.1]
    exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr hl)).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hz hd.ne')

/-- The transition can be arbitrarily thin. The scale M absorbs the
angular shear and the sign needs only monotonicity of the radial cutoff. -/
theorem blend_positive (hs : Cutoff σ r s) (hd : 0 < d)
    {K : Set ℂ} (hK : IsCompact K) (hn : ∀ z ∈ K, z ≠ 0) (hq : AnalyticOnNhd ℂ q K)
    (hx : ∀ z ∈ K, 0 < ((d:ℂ) + z * deriv q z).re) :
    ∃ B : ℝ, ∀ M ≥ B, ∀ z ∈ K, 0 < (fderiv ℝ (blend d q σ M) z).det := by
  let A := slope d q σ
  have ha (z) (hz : z ∈ K) : 0 < (A z).re := slope_pos hs hd (hx z hz)
  have hc : ContinuousOn A K := by
    have hc' : Continuous (fun z : ℂ => (σ (‖z‖^2):ℂ)) :=
      Complex.continuous_ofReal.comp (hs.smooth.continuous.comp (by fun_prop))
    exact continuousOn_const.add (hc'.continuousOn.mul
      (continuousOn_id.mul hq.deriv.continuousOn))
  let t (z : ℂ) := -((A z).re * (q z).re + (A z).im * (q z).im) / (A z).re
  have ht : ContinuousOn t K := by
    have hq' := hq.continuousOn
    have hr := Complex.continuous_re.comp_continuousOn hc
    exact ((hr.mul (Complex.continuous_re.comp_continuousOn hq')).add
      ((Complex.continuous_im.comp_continuousOn hc).mul
        (Complex.continuous_im.comp_continuousOn hq'))).neg.div hr (fun z hz => (ha z hz).ne')
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn ht
  refine ⟨B,fun M hM z hz => ?_⟩
  have he : t z ≤ M := (le_abs_self _).trans ((hB z hz).trans hM)
  have he' := (div_le_iff₀ (ha z hz)).mp he
  have he'' : 0 ≤ (A z).re * ((q z).re + M) + (A z).im * (q z).im := by linarith
  have hu : A z ≠ 0 := fun h => (ha z hz).ne' (by simp [h])
  have hv : blend d q σ M z ≠ 0 := mul_ne_zero (pow_ne_zero _ (hn z hz)) (Complex.exp_ne_zero _)
  have ht' : 0 ≤ deriv σ (‖z‖^2) := hs.mono.deriv_nonneg
  apply pos_of_mul_pos_left _ (sq_nonneg ‖z‖)
  rw [blend_det (hq z hz) hs.smooth hd M]
  exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))
      (mul_nonneg (by positivity) he''))

end LeanLibrary.Surgery
