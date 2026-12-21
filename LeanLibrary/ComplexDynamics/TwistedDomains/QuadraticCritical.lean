module

public import LeanLibrary.ComplexDynamics.TwistedDomains.Defs

public section

namespace LeanLibrary.TwistedDomains

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation

theorem quad_critical {l : ℂ} (hl : l ≠ 0) (z : ℂ) :
    deriv (twist Qzero l) z = 0 ↔ z = quadPoint l := by
  -- BEGIN PROOF
  have hd : HasDerivAt (fun w : ℂ => l * w) l z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul l
  have he : deriv (twist Qzero l) z = l * (1 + (27/8) * (l*z)) := by
    change deriv (fun w : ℂ => l*w + (27/16)*(l*w)^2) z = _
    rw [deriv_fun_add hd.differentiableAt ((hd.fun_pow 2).differentiableAt.const_mul _),
      hd.deriv, deriv_const_mul_field, (hd.fun_pow 2).deriv]
    ring
  rw [he, mul_eq_zero, or_iff_right hl, quadPoint, eq_div_iff hl]
  constructor
  · intro h
    linear_combination (8/27 : ℂ) * h
  · intro h
    linear_combination (27/8 : ℂ) * h
  -- END PROOF

end LeanLibrary.TwistedDomains
