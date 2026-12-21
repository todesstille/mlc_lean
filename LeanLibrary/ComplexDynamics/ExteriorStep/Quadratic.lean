module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs
public import LeanLibrary.ComplexDynamics.ExteriorStep.Disks

/-! The quadratic map on the same pair of half-planes. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorStep

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

open LeanLibrary.NearParabolicFamily
variable {e : ℂ} {s : ℝ}

def quad (z : ℂ) := z + 6.75 + 45.5625 / (z - 6.75)

theorem quad_eq (hz : 6.75 < ‖z‖) : F Qzero z = quad z := by
  have hn := norm_pos_iff.mp (by linarith : 0 < ‖z‖)
  have he : z - 6.75 ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne norm
    (show ‖z‖ ≠ ‖(6.75:ℂ)‖ by norm_num; linarith))
  have hh : Qzero (-4 / z) = -4 * (z - 6.75) / z^2 := by
    unfold Qzero
    field_simp
    ring
  rw [F,hh,quad]
  field_simp
  ring

theorem quad_regular (hz : 6.75 < ‖z‖) :
    AnalyticAt ℂ (F Qzero) z ∧ deriv (F Qzero) z = 1 - 45.5625 / (z - 6.75)^2 := by
  have he : z - 6.75 ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne norm
    (show ‖z‖ ≠ ‖(6.75:ℂ)‖ by norm_num; linarith))
  have hh : F Qzero =ᶠ[𝓝 z] quad := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)]
      with u hu using quad_eq hu
  have ha : AnalyticAt ℂ quad z := (analyticAt_id.fun_add analyticAt_const).fun_add
    (analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const) he)
  refine ⟨ha.congr hh.symm,?_⟩
  rw [hh.deriv_eq]
  unfold quad
  erw [(((hasDerivAt_id' z).add_const 6.75).add
    ((hasDerivAt_const _ (45.5625:ℂ)).div ((hasDerivAt_id' z).sub_const 6.75) he)).deriv]
  ring

theorem quad_proj (he : Direction e) (z : ℂ) :
    (z * conj e).re - 5.853 ≤ ((z - 6.75) * conj e).re := by
  rw [sub_mul,sub_re,show ((6.75:ℂ) * conj e).re = 6.75 * e.re by norm_num]
  linarith [he.hi]

theorem quad_pole (he : Direction e) (hs : 0 ≤ s)
    (hz : 45.5625 ≤ 2 * s * (z * conj e).re) :
    ‖45.5625 / z - s * conj e‖ ≤ s := by
  have hx : 49 ≤ 2 * s * ((((49 / 45.5625 : ℝ) : ℂ) * z) * conj e).re := by
    rw [mul_assoc _ z, mul_re, ofReal_re, ofReal_im]
    linarith
  have h := pole_disk he.unit hs hx
  push_cast at h
  convert h using 3
  ring

theorem quad_near (he : Direction e) (hz : 12.5 ≤ (z * conj e).re) :
    ‖45.5625 / (z - 6.75) - 3.46 * conj e‖ ≤ 3.46 := by
  convert quad_pole (z := z-6.75) he (by norm_num : (0:ℝ) ≤ 3.46)
    (by linarith [quad_proj he z]) using 1

theorem quad_far (he : Direction e) (hz : 23.38 ≤ (z * conj e).re) :
    ‖45.5625 / (z - 6.75) - 1.30 * conj e‖ ≤ 1.30 := by
  convert quad_pole (z := z-6.75) he (by norm_num : (0:ℝ) ≤ 1.30)
    (by linarith [quad_proj he z]) using 1

theorem double_proj (he : Direction e) :
    0.499 ≤ (conj e * conj e).re ∧ (conj e * conj e).re ≤ 0.504 := by
  have hh : e.re * e.re + e.im * e.im = 1 := by
    rw [← normSq_apply,normSq_eq_norm_sq,he.unit,one_pow]
  rw [mul_re,conj_re,conj_im]
  constructor <;> nlinarith [he.lo,he.hi]

theorem quad_inj (he : Direction e) :
    InjOn (F Qzero) {z : ℂ | 12.5 ≤ (z * conj e).re} := by
  intro z hz w hw heq
  have hz' : 12.5 ≤ (z * conj e).re := hz
  have hw' : 12.5 ≤ (w * conj e).re := hw
  have ha := hz'.trans (proj_norm e he.unit z)
  have hb := hw'.trans (proj_norm e he.unit w)
  rw [quad_eq (by linarith), quad_eq (by linarith)] at heq
  have hn : ∀ u : ℂ, 12.5 ≤ ‖u‖ → u - 6.75 ≠ 0 :=
    fun u hu => sub_ne_zero.mpr (ne_of_apply_ne norm
      (show ‖u‖ ≠ ‖(6.75:ℂ)‖ by norm_num; linarith))
  have hx : (z - w) * ((z - 6.75) * (w - 6.75) - 45.5625) = 0 := by
    unfold quad at heq
    field_simp [hn z ha,hn w hb] at heq
    linear_combination heq
  rcases mul_eq_zero.mp hx with h|h
  · exact sub_eq_zero.mp h
  · have hh : 45.5625 / (z - 6.75) = w - 6.75 := by
      rw [div_eq_iff (hn z ha), mul_comm, (sub_eq_zero.mp h)]
    have hk := quad_near he hz'
    rw [hh] at hk
    have hc := (proj_norm e he.unit _).trans hk
    rw [sub_mul, sub_re, mul_assoc (3.46:ℂ),
      show ((3.46:ℂ) * (conj e * conj e)).re = 3.46 * (conj e * conj e).re by norm_num] at hc
    linarith [(double_proj he).2,quad_proj he w]

theorem quad_deriv (he : Direction e) (hz : 23.38 ≤ (z * conj e).re) :
    ‖1 - deriv (F Qzero) z‖ ≤ 0.16 := by
  have hh : 17.52 ≤ ‖z - 6.75‖ := by
    linarith [quad_proj he z,proj_norm e he.unit (z - 6.75)]
  rw [(quad_regular (by linarith [proj_norm e he.unit z] : 6.75 < ‖z‖)).2, sub_sub_cancel,
    norm_div, norm_pow,show ‖(45.5625:ℂ)‖ = 45.5625 by norm_num]
  have : 0 < ‖z-6.75‖ := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end LeanLibrary.ExteriorStep
