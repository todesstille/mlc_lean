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

theorem twist_critical {h φ : ℂ → ℂ} (r : Represents h φ) {l z : ℂ} (hl : l ≠ 0)
    (hz : z ∈ twistedDomain φ l) :
    AnalyticAt ℂ (twist h l) z ∧ (deriv (twist h l) z = 0 ↔ z = cp φ l) := by
  -- BEGIN PROOF
  obtain ⟨han, hcrit⟩ := only_critical r (show l * z ∈ φ '' domainV from hz)
  have hlmul : HasDerivAt (fun w : ℂ => l * w) l z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul l
  have hd : deriv (twist h l) z = deriv h (l * z) * l :=
    (han.differentiableAt.hasDerivAt.comp z hlmul).deriv
  refine ⟨?_, ?_⟩
  · change AnalyticAt ℂ (h ∘ fun w : ℂ => l * w) z
    exact han.comp_of_eq (analyticAt_const.fun_mul analyticAt_id) rfl
  · rw [hd, mul_eq_zero, or_iff_left hl, hcrit, cp, eq_div_iff hl, mul_comm z l]
  -- END PROOF

end LeanLibrary.TwistedDomains
