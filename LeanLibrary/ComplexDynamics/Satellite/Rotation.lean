module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem rotation_slope {q : ℕ} {A B b : ℂ → ℂ}
    (hq : 0 < q) (hA : A =ᶠ[𝓝 0] fun t => turn ((q : ℂ) * b t))
    (ha : A 0 = 1) (hb : DifferentiableAt ℂ b 0)
    (hB : B =ᶠ[𝓝 0] turn) (hd : HasDerivAt B (-(q : ℂ) * deriv A 0) 0) :
    HasDerivAt b (-(1 : ℂ) / (q : ℂ) ^ 2) 0 := by
  -- BEGIN PROOF
  let K : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hK : K ≠ 0 := Complex.two_pi_I_ne_zero
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hturn : HasDerivAt turn K 0 := by
    change HasDerivAt (fun t => Complex.exp (K * t)) K 0
    have h := ((hasDerivAt_id' (0 : ℂ)).const_mul K).cexp
    simpa only [mul_zero, Complex.exp_zero, one_mul, mul_one] using h
  have hB' : deriv B 0 = K := (hturn.congr_of_eventuallyEq hB).deriv
  have hexp : Complex.exp (K * ((q : ℂ) * b 0)) = 1 :=
    hA.eq_of_nhds.symm.trans ha
  have hA' : deriv A 0 = K * ((q : ℂ) * deriv b 0) := by
    have h := ((hb.hasDerivAt.const_mul (q : ℂ)).const_mul K).cexp
    rw [hexp, one_mul] at h
    exact (h.congr_of_eventuallyEq hA).deriv
  have heq : K = -(q : ℂ) * (K * ((q : ℂ) * deriv b 0)) := by
    calc
      K = -(q : ℂ) * deriv A 0 := hB'.symm.trans hd.deriv
      _ = -(q : ℂ) * (K * ((q : ℂ) * deriv b 0)) := by rw [hA']
  have hscaled : (1 : ℂ) = -(deriv b 0 * (q : ℂ) ^ 2) := by
    apply mul_left_cancel₀ hK
    calc
      K * 1 = K := mul_one _
      _ = -(q : ℂ) * (K * ((q : ℂ) * deriv b 0)) := heq
      _ = K * -(deriv b 0 * (q : ℂ) ^ 2) := by ring
  apply hb.hasDerivAt.congr_deriv
  symm
  apply (div_eq_iff (pow_ne_zero 2 hq')).mpr
  simpa only [neg_neg] using congrArg Neg.neg hscaled
  -- END PROOF

end LeanLibrary.Satellite
