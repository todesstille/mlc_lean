module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Defs

public section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem rational_regular {w : ℂ} (hm : w ≠ -1) (hp : w ≠ 1) :
    AnalyticAt ℂ L w ∧ deriv L w ≠ 0 := by
  -- BEGIN PROOF
  have hw : (1 : ℂ) + w ≠ 0 := by
    intro he
    apply hm
    linear_combination he
  have hden := pow_ne_zero 2 hw
  refine ⟨?_, ?_⟩
  · exact (analyticAt_const.fun_mul analyticAt_id).fun_div
      ((analyticAt_const.fun_add analyticAt_id).fun_pow 2) hden
  · have hnum : HasDerivAt (fun z : ℂ => -4 * z) (-4) w := by
      simpa only [mul_one] using (hasDerivAt_id' w).const_mul (-4)
    have hshift : HasDerivAt (fun z : ℂ => 1 + z) 1 w := (hasDerivAt_id' w).const_add 1
    have hpow : HasDerivAt (fun z : ℂ => (1 + z) ^ 2) (2 * (1 + w)) w := by
      simpa using hshift.fun_pow 2
    have hd := (hnum.fun_div hpow hden).deriv
    have heq : deriv L w = 4 * (w - 1) / (1 + w) ^ 3 := by
      change deriv (fun z : ℂ => -4 * z / (1 + z) ^ 2) w = _
      rw [hd]
      field_simp [hw]
      ring
    rw [heq]
    exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hp)) (pow_ne_zero 3 hw)
  -- END PROOF

end LeanLibrary.InouShishikuraDomain
