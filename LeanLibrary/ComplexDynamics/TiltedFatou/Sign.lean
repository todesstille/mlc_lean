module

public import LeanLibrary.ComplexDynamics.TiltedFatou.Direction

/-! Selection of the derivative cone directly from the Abel equation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TiltedFatou

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

/-- A complex secant and a derivative have the same projection on any
specified axis. The point on the chord can depend on that axis. -/
theorem projected_mean {S : Set ℂ} (hs : Convex ℝ S) (hg : AnalyticOnNhd ℂ g S)
    (hz : z ∈ S) (hw : w ∈ S) (hne : w ≠ z) (q : ℂ) :
    ∃ x ∈ S, (deriv g x * q).re = ((g w - g z) / (w - z) * q).re := by
  let L : ℂ → ℂ := fun t => z + t * (w-z)
  let G : ℂ → ℂ := fun t => g (L t) / (w-z) * q
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : L t ∈ S := by
    simpa only [real_smul] using hs.add_smul_sub_mem hz hw ht
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => (G t).re) (deriv g (L t) * q).re t := by
    have hl : HasDerivAt L (w-z) (t:ℂ) := by
      apply (((hasDerivAt_id' (t:ℂ)).mul_const (w-z)).const_add z).congr_deriv
      ring
    have hx : HasDerivAt G (deriv g (L t) * q) (t:ℂ) := by
      apply ((((hg _ (hm t ht)).differentiableAt.hasDerivAt.comp (t:ℂ) hl).div_const
        (w-z)).mul_const q).congr_deriv
      rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
    exact hx.real_of_complex
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => (G t).re)
    (fun t : ℝ => (deriv g (L t) * q).re) zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  refine ⟨L t,hm _ (Ioo_subset_Icc_self ht),?_⟩
  rw [he, sub_zero, div_one, ← sub_re, ← sub_mul, sub_div]
  simp [L]

def deep (e : ℂ) := {z : ℂ | 23.38 ≤ (z * conj e).re}

theorem deep_inside (e : ℂ) : deep e ⊆ Golusin.half e 12.5 := by
  intro z hz
  change 23.38 ≤ (z * conj e).re at hz
  change 12.5 < (z * conj e).re
  linarith

theorem deep_analytic (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ) (he : Direction e) :
    AnalyticOnNhd ℂ (coord f Φ) (deep e) :=
  (half_abel hf hc he).analyticOnNhd.mono (deep_inside e)

/-- The nonzero real projection has positive sign: its average along an
Abel step is Re(1/(F(z)-z)), which is positive. -/
theorem derivative_positive (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ)
    (he : Direction e) (hz : z ∈ deep e) : 0 < (deriv (coord f Φ) z).re := by
  have hz' : 23.38 ≤ (z * conj e).re := hz
  obtain ⟨hp,hr,_⟩ := ExteriorStep.advance hf he
    (by linarith : 12.5 ≤ (z * conj e).re)
  have hw : F f z ∈ deep e := show 23.38 ≤ (F f z * conj e).re by linarith
  have hn : F f z ≠ z := by intro h;rw [h] at hr;linarith
  have hs : Convex ℝ (deep e) := projection_convex e _
  have ha := deep_analytic hf hc he
  obtain ⟨x,hx,h⟩ := projected_mean hs ha hz hw hn 1
  rw [mul_one,mul_one,(half_abel hf hc he).map_apply (deep_inside e hz),
    add_sub_cancel_left,one_div,inv_re,sub_re] at h
  have hh : 0 < (deriv (coord f Φ) x).re := by
    rw [h]
    exact div_pos (by linarith) (normSq_pos.mpr (sub_ne_zero.mpr hn))
  by_contra! hle
  obtain ⟨y,hy,hy'⟩ := hs.isPreconnected.intermediate_value hz hx
    (continuous_re.comp_continuousOn ha.deriv.continuousOn)
    (show (0:ℝ) ∈ Icc (deriv (coord f Φ) z).re (deriv (coord f Φ) x).re from ⟨hle,hh.le⟩)
  exact (derivative_unsigned hf hc he hy).1 hy'

theorem derivative_ratio (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ)
    (he : Direction e) (hz : z ∈ deep e) :
    |(deriv (coord f Φ) z).im| ≤ 0.72 * (deriv (coord f Φ) z).re := by
  simpa only [abs_of_pos (derivative_positive hf hc he hz)] using
    (derivative_unsigned hf hc he hz).2

end LeanLibrary.TiltedFatou
