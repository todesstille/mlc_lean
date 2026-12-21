module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem direction_unique {c a u v A : ℂ} {ν m : ℕ}
    (hν : 0 < ν) (hu : direction ν A u) (hv : direction ν A v)
    (C : Chart c a u ν m) (D : Chart c a v ν m)
    {z : ℂ} (hc : z ∈ C.petal) (hd : z ∈ D.petal) :
    u = v := by
  -- BEGIN PROOF
  obtain ⟨W, hW, hWz⟩ := hc
  obtain ⟨V, hV, hVz⟩ := hd
  have hlabel {w : ℂ} (hw : direction ν A w) (B : Chart c a w ν m)
      {P : ℂ} (hP : B.R < P.re) (hPz : B.ι P = z) :
      (-(ν : ℂ) * A) * (z - a) ^ ν = P⁻¹ := by
    have hPne := Complex.ne_zero_of_re_pos (B.radius.trans hP)
    rw [← hPz, B.formula]
    change (-(ν : ℂ) * A) * (a + w * exp (-(log P / (ν : ℂ))) - a) ^ ν = P⁻¹
    rw [add_sub_cancel_left, mul_pow, ← mul_assoc, hw.2, one_mul, chart_power hPne hν]
  have hWV : W = V := inv_injective ((hlabel hu C hW hWz).symm.trans (hlabel hv D hV hVz))
  have heq : C.ι W = D.ι W := hWz.trans (hWV.symm ▸ hVz.symm)
  rw [C.formula, D.formula] at heq
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (add_left_cancel heq)
  -- END PROOF

end LeanLibrary.QuadraticContact
