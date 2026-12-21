module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem resolved_germ (q : ℕ) {A J : ℂ → ℂ}
    (hA : AnalyticAt ℂ A 0) (hJ : AnalyticAt ℂ J 0) (ha : A 0 = 1) :
    AnalyticAt ℂ (resolved q A J) 0 ∧ resolved q A J 0 = 1 ∧
    HasDerivAt (resolved q A J) (-(q : ℂ) * deriv A 0) 0 := by
  -- BEGIN PROOF
  let u : ℂ → ℂ := fun t ↦ A t - 1
  let N : ℂ → ℂ := fun t ↦ (q : ℂ) * u t
  let D : ℂ → ℂ := fun t ↦ 1 + J t * u t
  have hu : AnalyticAt ℂ u 0 := hA.fun_sub analyticAt_const
  have hN : AnalyticAt ℂ N 0 := analyticAt_const.fun_mul hu
  have hD : AnalyticAt ℂ D 0 := analyticAt_const.fun_add (hJ.fun_mul hu)
  have hN0 : N 0 = 0 := by simp [N, u, ha]
  have hD0 : D 0 = 1 := by simp [D, u, ha]
  have hDne : D 0 ≠ 0 := hD0.trans_ne one_ne_zero
  refine ⟨analyticAt_const.fun_sub (hN.fun_div hD hDne), ?_, ?_⟩
  · change 1 - N 0 / D 0 = 1
    rw [hN0, zero_div, sub_zero]
  · have hdu : HasDerivAt u (deriv A 0) 0 :=
      hA.differentiableAt.hasDerivAt.sub_const 1
    have hdN : HasDerivAt N ((q : ℂ) * deriv A 0) 0 := hdu.const_mul (q : ℂ)
    have hdD : HasDerivAt D (deriv D 0) 0 := hD.differentiableAt.hasDerivAt
    exact (((hdN.fun_div hdD hDne).const_sub 1).congr_deriv
      (by simp [hN0, hD0, neg_mul]))
  -- END PROOF

end LeanLibrary.Satellite
