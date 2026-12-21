module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem chart_slope {q : ℕ} {m : ℤ} {b v : ℂ → ℂ}
    (hq : 0 < q) (hm : m.natAbs = q)
    (hb : b =ᶠ[𝓝 0] fun t => 1 / ((m : ℂ) - v t))
    (hv : v 0 = 0) (hd : DifferentiableAt ℂ v 0)
    (hs : HasDerivAt b (-(1 : ℂ) / (q : ℂ) ^ 2) 0) :
    HasDerivAt v (-1) 0 := by
  -- BEGIN PROOF
  have hmpos : 0 < m.natAbs := hm.symm ▸ hq
  have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast (Int.natAbs_pos.mp hmpos)
  have hsqInt : (q : ℤ) ^ 2 = m ^ 2 := by
    simpa [hm] using Int.natAbs_pow_two m
  have hsq : (q : ℂ) ^ 2 = (m : ℂ) ^ 2 := by exact_mod_cast hsqInt
  have hquot : HasDerivAt (fun t => 1 / ((m : ℂ) - v t))
      (deriv v 0 / (m : ℂ) ^ 2) 0 := by
    have hdenom : (m : ℂ) - v 0 ≠ 0 := by simpa [hv] using hmne
    simpa [hv] using
      (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_div (hd.hasDerivAt.const_sub (m : ℂ)) hdenom
  have hEq := (hquot.congr_of_eventuallyEq hb).unique hs
  rw [hsq] at hEq
  exact hd.hasDerivAt.congr_deriv ((div_left_inj₀ (pow_ne_zero 2 hmne)).mp hEq)
  -- END PROOF

end LeanLibrary.Satellite
