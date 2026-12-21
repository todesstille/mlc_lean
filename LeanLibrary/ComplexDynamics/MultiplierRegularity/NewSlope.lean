module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem new_multiplier_regular {q : ℕ} {L μ : ℂ → ℂ} (hq : 0 < q)
    (ha : AnalyticAt ℂ L 0) (hn : L 0 ≠ 0) (hd : deriv L 0 ≠ 0)
    (hm : HasDerivAt μ (-(q : ℂ) * deriv (fun t => L t ^ q) 0) 0) :
    deriv μ 0 ≠ 0 := by
  -- BEGIN PROOF
  have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [hm.deriv, (ha.differentiableAt.hasDerivAt.fun_pow q).deriv]
  exact mul_ne_zero (neg_ne_zero.mpr hqne) (mul_ne_zero (mul_ne_zero hqne (pow_ne_zero _ hn)) hd)
  -- END PROOF

end LeanLibrary.MultiplierRegularity
