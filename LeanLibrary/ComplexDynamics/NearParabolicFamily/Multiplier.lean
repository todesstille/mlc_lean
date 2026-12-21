module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs

public section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem second_multiplier {h : ℂ → ℂ} {l z : ℂ} (hl : l ≠ 0)
    (hh : AnalyticAt ℂ h (l*z))
    (hs : slopeMap h (l*z) = l⁻¹)
    (hd : deriv h (l*z) = slopeMap h (l*z) + l*z * deriv (slopeMap h) (l*z)) :
    deriv (twist h l) z = 1 + l^2*z * deriv (slopeMap h) (l*z) := by
  -- BEGIN PROOF
  have hl' : HasDerivAt (fun w : ℂ => l * w) l z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul l
  have hcomp := (hh.differentiableAt.hasDerivAt.comp z hl').deriv
  change deriv (twist h l) z = deriv h (l * z) * l at hcomp
  rw [hcomp, hd, hs, add_mul, inv_mul_cancel₀ hl]
  ring
  -- END PROOF

end LeanLibrary.NearParabolicFamily
