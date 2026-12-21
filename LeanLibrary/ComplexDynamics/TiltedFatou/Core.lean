module

public import LeanLibrary.ComplexDynamics.ExteriorStep.Result
public import LeanLibrary.ComplexDynamics.FatouRange.Result

/-! Construction of one common attracting coordinate on the two invariant planes. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TiltedFatou

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

/-- The right half-plane already covered by the critical petal. -/
def core := {z : ℂ | 27 < z.re}

def old (Φ : ℂ → ℂ) (z : ℂ) := Φ (-4 / z)

def coord (f Φ : ℂ → ℂ) := backward (F f) (old Φ) core

theorem core_open : IsOpen core := isOpen_lt continuous_const continuous_re

theorem undo (z : ℂ) : -4 / (-4 / z) = z := by
  rw [div_div_eq_mul_div]
  field_simp

theorem petal_mem (hz : 27 ≤ z.re) : -4 / z ∈ petal := by
  have he : -(-4 / z) / 2 = 2 / z := by ring
  change 27/2 ≤ (-(-4 / z) / 2)⁻¹.re
  rw [he,inv_div, div_ofNat_re]
  linarith

theorem side (hz : 27 ≤ z.re) : ∃ e, Direction e ∧ 23.38 ≤ (z * conj e).re := by
  have h := mul_le_mul_of_nonneg_right upper_direction.lo (by linarith : 0 ≤ z.re)
  by_cases hi : 0 ≤ z.im
  · refine ⟨upper,upper_direction,?_⟩
    rw [mul_re,conj_re,conj_im,upper_im]
    linarith
  · refine ⟨conj upper,lower_direction,?_⟩
    rw [starRingEnd_self_apply,mul_re,upper_im]
    linarith

theorem core_entry (hf : f ∈ baseClass) (hz : 27 ≤ z.re) : F f z ∈ core := by
  obtain ⟨e,he,h⟩ := side hz
  change 27 < (F f z).re
  linarith [(ExteriorStep.advance hf he (by linarith : 12.5 ≤ (z * conj e).re)).2.1]

theorem old_abel (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ) :
    IsAbelFatouCoordOn (F f) (old Φ) core := by
  refine isAbelFatouCoordOn_iff.mpr ⟨core_open,?_,?_,?_,?_⟩
  · intro z hz
    change 27 < z.re at hz
    have hn : z ≠ 0 := by intro h; rw [h,zero_re] at hz; linarith
    exact (hc.abel.analyticOnNhd _ (hc.contains (petal_mem hz.le))).comp
      (analyticAt_const.fun_div analyticAt_id hn)
  · intro z hz w hw he
    change 27 < z.re at hz
    change 27 < w.re at hw
    have hh := hc.abel.injOn (hc.contains (petal_mem hz.le)) (hc.contains (petal_mem hw.le)) he
    exact (undo z).symm.trans ((congrArg (fun u => -4 / u) hh).trans (undo w))
  · intro z hz
    exact core_entry hf (le_of_lt (show 27 < z.re from hz))
  · intro z hz
    rw [old,F,undo]
    exact hc.abel.map_apply (hc.contains (petal_mem (le_of_lt (show 27 < z.re from hz))))

end LeanLibrary.TiltedFatou
