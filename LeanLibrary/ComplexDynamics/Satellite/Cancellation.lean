module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem resolve_index {q : ℕ} (hq : 0 < q)
    {A J : ℂ → ℂ} {t v : ℂ} (ha : A t ≠ 1) (hv : v ≠ 1)
    (he : J t = (1 - A t)⁻¹ + (q : ℂ) * (1 - v)⁻¹) :
    resolved q A J t = v := by
  -- BEGIN PROOF
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have ha' : A t - 1 ≠ 0 := sub_ne_zero.mpr ha
  have ha'' : 1 - A t ≠ 0 := sub_ne_zero.mpr ha.symm
  have hv' : 1 - v ≠ 0 := sub_ne_zero.mpr hv.symm
  have hD : 1 + J t * (A t - 1) = (q : ℂ) * (A t - 1) / (1 - v) := by
    rw [he]
    field_simp [ha'', hv']
    ring
  rw [resolved, hD, div_div_eq_mul_div, mul_comm _ (1 - v),
    mul_div_cancel_right₀ _ (mul_ne_zero hq' ha'), sub_sub_cancel]
  -- END PROOF

end LeanLibrary.Satellite
